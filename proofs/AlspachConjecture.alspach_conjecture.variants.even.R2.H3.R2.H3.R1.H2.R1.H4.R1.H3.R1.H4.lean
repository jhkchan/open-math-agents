import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! Even-order cycle decompositions. -/

/- Circulant -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

def Circulant (n : ℕ) [NeZero n] (S : Finset ℕ) : SimpleGraph (Fin n) :=
  circulantGraph {d | d.val ∈ S}

open Classical in
def Realizes {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (m : Multiset ℕ) : Prop :=
  ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ lengths C = m

variable {V : Type*} {G H K : SimpleGraph V}

def liftCycle (h : G ≤ K) (c : Cycle G) : Cycle K :=
  ⟨c.base, c.walk.mapLe h, c.isCycle.map (by exact Function.injective_id)⟩

@[simp] theorem lift_edges (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).edges = c.edges := c.walk.edges_mapLe_eq_edges h

@[simp] theorem lift_length (h : G ≤ K) (c : Cycle G) :
    (liftCycle h c).length = c.length := c.walk.length_mapLe h

open Classical in
private theorem count_lift [DecidableEq V] (h : G ≤ K) (C : Multiset (Cycle G)) (e : Sym2 V) :
    ((C.map (liftCycle h)).filter fun c => e ∈ c.edges).card =
      (C.filter fun c => e ∈ c.edges).card := by
  induction C using Multiset.induction_on with
  | empty => simp
  | cons a s ih => by_cases he : e ∈ a.edges <;> simp [he, ih]

open Classical in
private theorem count_edges [Fintype V] [DecidableEq V] (C : Multiset (Cycle G)) (hc : IsCycleDecomposition G C)
    (e : Sym2 V) : (C.filter fun c => e ∈ c.edges).card = if e ∈ G.edgeSet then 1 else 0 := by
  split_ifs with he
  · exact hc e (mem_edgeFinset.mpr he)
  · suffices C.filter (fun c => e ∈ c.edges) = 0 by simp [this]
    apply Multiset.eq_zero_iff_forall_notMem.mpr
    intro c hc'
    exact he (c.walk.edges_subset_edgeSet (Multiset.mem_filter.mp hc').2)

theorem join [Fintype V] [DecidableEq V] {m r : Multiset ℕ} (hg : G ≤ K) (hh : H ≤ K)
    (partition : ∀ e ∈ K.edgeSet, e ∈ H.edgeSet ↔ e ∉ G.edgeSet)
    (a : Realizes G m) (b : Realizes H r) : Realizes K (m + r) := by
  classical
  obtain ⟨A, hA, rfl⟩ := a
  obtain ⟨B, hB, rfl⟩ := b
  refine ⟨A.map (liftCycle hg) + B.map (liftCycle hh), ?_, ?_⟩
  · intro e he
    rw [Multiset.filter_add, Multiset.card_add, count_lift, count_lift,
      count_edges A hA, count_edges B hB]
    have := partition e (mem_edgeFinset.mp he)
    split_ifs <;> tauto
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- Difference -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

variable {n : ℕ} [NeZero n] {S : Finset ℕ}

def Short (n : ℕ) (S : Finset ℕ) : Prop := ∀ d ∈ S, 0 < d ∧ 2*d < n

def stepEdge (p : Fin n) (d : ℕ) : Sym2 (Fin n) := s(p, p + (d : Fin n))

theorem step_unique {p q : Fin n} {d f : ℕ} (hd : 0 < d ∧ 2*d < n)
    (hf : 0 < f ∧ 2*f < n) (he : stepEdge p d = stepEdge q f) : p = q ∧ d = f := by
  rcases Sym2.eq_iff.mp he with ⟨rfl,h⟩ | ⟨h,h'⟩
  · have hc := congrArg Fin.val (add_left_cancel h)
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show d < n by omega),
      Nat.mod_eq_of_lt (show f < n by omega)] at hc
    exact ⟨rfl,hc⟩
  · have hz : ((f+d : ℕ) : Fin n) = 0 := by
      push_cast
      rw [h, add_assoc] at h'
      exact add_left_cancel (h'.trans (add_zero q).symm)
    have hz' := congrArg Fin.val hz
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt (show f+d < n by omega), Fin.val_zero] at hz'
    omega

theorem circulant_edge_iff (short : Short n S) (e : Sym2 (Fin n)) :
    e ∈ (Circulant n S).edgeSet ↔ ∃ d ∈ S, ∃ p : Fin n, e = stepEdge p d := by
  induction e using Sym2.ind with
  | h a b =>
    change (a ≠ b ∧ ((a-b).val ∈ S ∨ (b-a).val ∈ S)) ↔ _
    constructor
    · rintro ⟨_,hab|hba⟩
      · exact ⟨_,hab,b,by simp [stepEdge]⟩
      · exact ⟨_,hba,a,by simp [stepEdge]⟩
    · rintro ⟨d,hd,p,he⟩
      obtain ⟨dp,db⟩ := short d hd
      have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
      have nz : (d : Fin n) ≠ 0 := by intro hz; rw [hz] at val; simp at val; omega
      rcases Sym2.eq_iff.mp he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> subst a <;> subst b <;> simp_all

def shift (t : Fin n) : Circulant n S →g Circulant n S where
  toFun x := x+t
  map_rel' := (circulantGraph_adj_translate).mpr

def shiftCycle (t : Fin n) (c : Cycle (Circulant n S)) : Cycle (Circulant n S) :=
  ⟨c.base+t, c.walk.map (shift t), c.isCycle.map (add_left_injective t)⟩

@[simp] theorem shift_length (t : Fin n) (c : Cycle (Circulant n S)) :
    (shiftCycle t c).length = c.length := c.walk.length_map _

private theorem step_shift (p t : Fin n) (d : ℕ) :
    Sym2.map (fun x => x+t) (stepEdge p d) = stepEdge (p+t) d := by
  simp [stepEdge, add_right_comm]

theorem develop (short : Short n S) (c : Cycle (Circulant n S)) (origin : ℕ → Fin n)
    (starter : ∀ e, e ∈ c.edges ↔ ∃ d ∈ S, e = stepEdge (origin d) d) :
    Realizes (Circulant n S) (Multiset.replicate n c.length) := by
  classical
  have shifted (t : Fin n) (e : Sym2 (Fin n)) :
      e ∈ (shiftCycle t c).edges ↔ ∃ d ∈ S, e = stepEdge (origin d+t) d := by
    change e ∈ (c.walk.map (shift t)).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    constructor
    · rintro ⟨f,hf,rfl⟩
      obtain ⟨d,hd,rfl⟩ := (starter f).mp hf
      exact ⟨d,hd,step_shift ..⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨_,(starter _).mpr ⟨d,hd,rfl⟩,step_shift ..⟩
  refine ⟨Finset.univ.val.map (fun t => shiftCycle t c), ?_, ?_⟩
  · intro e he
    obtain ⟨d,hd,p,rfl⟩ := (circulant_edge_iff short e).mp (mem_edgeFinset.mp he)
    rw [Multiset.filter_map, Multiset.card_map]
    change (Finset.univ.filter _).card = 1
    apply Finset.card_eq_one_iff_existsUnique.mpr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, shifted]
    refine ⟨p-origin d, ⟨d, hd, by simp⟩, ?_⟩
    rintro t ⟨f,hf,ht⟩
    obtain ⟨hpos,rfl⟩ := step_unique (short d hd) (short f hf) ht
    rw [hpos]
    abel
  · simp [lengths, Function.comp_def]; rfl

end TwoHams
end

/- Relabel -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

def relabelCycle (f : G ≃g H) (c : Cycle G) : Cycle H :=
  ⟨f c.base, c.walk.map f.toHom, c.isCycle.map f.injective⟩

@[simp] theorem relabel_length (f : G ≃g H) (c : Cycle G) :
    (relabelCycle f c).length = c.length := c.walk.length_map _

theorem relabel_edges (f : G ≃g H) (c : Cycle G) (e : Sym2 V) :
    Sym2.map f e ∈ (relabelCycle f c).edges ↔ e ∈ c.edges := by
  change _ ∈ (c.walk.map f.toHom).edges ↔ _
  rw [Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨d,hd,he⟩ => (Sym2.map.injective f.injective he) ▸ hd,
    fun h => ⟨e,h,rfl⟩⟩

theorem relabel [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (f : G ≃g H) {m : Multiset ℕ} (hm : Realizes G m) : Realizes H m := by
  classical
  obtain ⟨C,hC,rfl⟩ := hm
  refine ⟨C.map (relabelCycle f), ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨u,rfl⟩ := f.surjective x
      obtain ⟨v,rfl⟩ := f.surjective y
      have hg : s(u,v) ∈ G.edgeFinset :=
        mem_edgeFinset.mpr (f.map_rel_iff.mp (mem_edgeFinset.mp he))
      change (Multiset.filter (fun c : Cycle H => Sym2.map f s(u,v) ∈ c.edges) _).card = 1
      rw [Multiset.filter_map, Multiset.card_map]
      simpa only [Function.comp_def, relabel_edges] using hC s(u,v) hg
  · simp [lengths, Multiset.map_map]

end TwoHams
end

/- HamiltonSteps -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

private theorem cycle_graph_ham {n : ℕ} (hn : 3 ≤ n) : Realizes (cycleGraph n) {n} := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+3 := ⟨n-3,by omega⟩
  classical
  let c : Cycle (cycleGraph (k+3)) := ⟨_,cycleGraph.cycle k,cycleGraph.isCycle_cycle⟩
  have hc : c.edges.toFinset = (cycleGraph (k+3)).edgeFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e he
      exact mem_edgeFinset.mpr (c.walk.edges_subset_edgeSet (List.mem_toFinset.mp he))
    · have h := (cycleGraph (k+3)).sum_degrees_eq_twice_card_edges
      simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      change (k+3)*2 = 2*(cycleGraph (k+3)).edgeFinset.card at h
      rw [List.card_toFinset, List.dedup_eq_self.mpr (show c.edges.Nodup from c.isCycle.edges_nodup)]
      change _ ≤ (cycleGraph.cycle k).edges.length
      rw [Walk.length_edges, cycleGraph.length_cycle]
      omega
  refine ⟨{c}, ?_, ?_⟩
  · intro e he
    have he' : e ∈ (cycleGraph (k+3)).edgeFinset := by
      convert he using 0
      congr!
    have hem : e ∈ c.edges := List.mem_toFinset.mp (hc ▸ he')
    rw [Multiset.filter_singleton, if_pos hem, Multiset.card_singleton]
  · simp [lengths,c, SimpleGraph.Cycle.length]

variable {n : ℕ} [NeZero n]

private theorem coprime_injective {d : ℕ} (hn : d.Coprime n) :
    Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
  intro x y h
  have hmod : d*x.val ≡ d*y.val [MOD n] := by
    have h' := congrArg Fin.val h
    simpa [Nat.ModEq, Fin.val_mul] using h'
  exact Fin.ext ((hmod.cancel_left_of_coprime hn.symm).eq_of_lt_of_lt x.isLt y.isLt)

theorem single_ham {d : ℕ} (hs : 0 < d ∧ 2*d < n) (hd : d.Coprime n) :
    Realizes (Circulant n {d}) {n} := by
  let f := fun x : Fin n => (d : Fin n)*x
  have hi : Function.Injective f := coprime_injective hd
  have val : ((d : Fin n)).val = d := Nat.mod_eq_of_lt (by omega)
  have unitVal : (1 : Fin n).val = 1 := by
    change 1 % n = 1
    exact Nat.mod_eq_of_lt (by omega)
  have iffD (x : Fin n) : x.val = d ↔ x = (d : Fin n) := by rw [Fin.ext_iff, val]
  have iffOne (x : Fin n) : x.val = 1 ↔ x = 1 := by rw [Fin.ext_iff, unitVal]
  let iso : cycleGraph n ≃g Circulant n {d} := {
    toEquiv := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
    map_rel_iff' := by
      intro x y
      change (f x ≠ f y ∧ ((f x-f y).val ∈ ({d} : Finset ℕ) ∨ (f y-f x).val ∈ ({d} : Finset ℕ))) ↔ _
      rw [cycleGraph_adj']
      simp only [Finset.mem_singleton, iffD, iffOne]
      have eq1 (x y : Fin n) : f x - f y = (d : Fin n) ↔ x-y = 1 := by
        change (d : Fin n)*x - (d : Fin n)*y = _ ↔ _
        rw [← mul_sub]
        simpa [f] using (show f (x-y) = f 1 ↔ x-y = 1 from hi.eq_iff)
      rw [eq1,eq1,hi.ne_iff]
      constructor
      · exact And.right
      · intro h
        refine ⟨?_,h⟩
        rintro rfl
        have : (0 : Fin n) = 1 := by simpa using h
        have := congrArg Fin.val this
        simp_all }
  exact relabel iso (cycle_graph_ham (by omega))

theorem join_jumps {S T : Finset ℕ} (hs : Short n (S ∪ T)) (hd : Disjoint S T)
    {a b : Multiset ℕ} (ha : Realizes (Circulant n S) a) (hb : Realizes (Circulant n T) b) :
    Realizes (Circulant n (S ∪ T)) (a+b) := by
  have hS : Short n S := fun d h => hs d (Finset.mem_union_left _ h)
  have hT : Short n T := fun d h => hs d (Finset.mem_union_right _ h)
  apply join (G := Circulant n S) (H := Circulant n T) _ _ _ ha hb
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_left _) (Finset.mem_union_left _)⟩
  · intro x y h
    exact ⟨h.1, h.2.imp (Finset.mem_union_right _) (Finset.mem_union_right _)⟩
  · intro e he
    rw [circulant_edge_iff hS, circulant_edge_iff hT]
    obtain ⟨d,hd',p,rfl⟩ := (circulant_edge_iff hs _).mp he
    constructor
    · rintro ⟨u,hu,q,hq⟩ ⟨v,hv,r,hr⟩
      have eq := (step_unique (hT u hu) (hS v hv) (hq.symm.trans hr)).2
      exact Finset.disjoint_left.mp hd hv (eq ▸ hu)
    · intro h
      refine ⟨d,?_,p,rfl⟩
      exact (Finset.mem_union.mp hd').resolve_left (fun hx => h ⟨d,hx,p,rfl⟩)

theorem coprime_hams (S : Finset ℕ) (hs : Short n S) (units : ∀ d ∈ S, d.Coprime n) :
    Realizes (Circulant n S) (Multiset.replicate S.card n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simp [lengths]⟩
    intro e he
    obtain ⟨_,h,_⟩ := (circulant_edge_iff hs _).mp (mem_edgeFinset.mp he)
    simp at h
  | @insert d S h ih =>
    have sub (k) (hk : k ∈ S) : k ∈ insert d S := Finset.mem_insert_of_mem hk
    have hb := ih (fun k hk => hs k (sub k hk)) (fun k hk => units k (sub k hk))
    have ha := single_ham (hs d (Finset.mem_insert_self ..)) (units d (Finset.mem_insert_self ..))
    have same : {d} ∪ S = insert d S := Finset.singleton_union _ _
    simpa [same, h, Multiset.replicate_succ, Multiset.singleton_add] using
      join_jumps (same.symm ▸ hs) (Finset.disjoint_singleton_left.mpr h) ha hb

end TwoHams
end

/- PrimeOrders -/
section
open SimpleGraph

namespace TwoHams

variable {n : ℕ} [NeZero n]

theorem complement_interval (w : ℕ) (_hw : w ≤ n/2) :
    Circulant n (Finset.Icc (w+1) (n/2)) = (Circulant n (Finset.Icc 1 w))ᶜ := by
  ext u v
  change (u ≠ v ∧ ((u-v).val ∈ Finset.Icc (w+1) (n/2) ∨ (v-u).val ∈ Finset.Icc (w+1) (n/2))) ↔
    u ≠ v ∧ ¬ (u ≠ v ∧ ((u-v).val ∈ Finset.Icc 1 w ∨ (v-u).val ∈ Finset.Icc 1 w))
  simp only [Finset.mem_Icc]
  rcases lt_trichotomy u v with h|rfl|h
  · rw [Fin.coe_sub_iff_lt.mpr h, Fin.coe_sub_iff_le.mpr h.le]
    have := u.isLt
    have : u.val < v.val := h
    omega
  · simp
  · rw [Fin.coe_sub_iff_le.mpr h.le, Fin.coe_sub_iff_lt.mpr h]
    have := v.isLt
    have : v.val < u.val := h
    omega

def ConsecutivePairs (n : ℕ) [NeZero n] := ∀ d : ℕ, 0 < d → 2*(d+1) < n →
  Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n)

end TwoHams
end

/- Ancestor -/
section
namespace TwoHams

abbrev rep (k d : ℕ) := Multiset.replicate k d

def parts (x y z : ℕ) := rep x 3 + rep y 4 + rep z 5

end TwoHams
end

/- MsLemma -/
section
namespace TwoHams

def bulk (n t q r h : ℕ) := parts (t*n) (q*n) (r*n) + rep h n

end TwoHams
end

/- SmallSpec -/
section
namespace TwoHams

def jumps (w : ℕ) : Finset ℕ :=
  if w = 5 ∨ w = 6 then insert (w+1) (Finset.Icc 1 (w-1)) else Finset.Icc 1 w

end TwoHams
end

/- ExceptionalPacking -/
section
open SimpleGraph AlspachConjecture Fin.NatCast

namespace TwoHams

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
local instance (n : ℕ) [NeZero n] (S : Finset ℕ) : DecidableRel (Circulant n S).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ≠ _ ∧ (_ ∈ S ∨ _ ∈ S)))

end TwoHams
end

/- Quadruples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem consecutive_quads {n a : ℕ} [NeZero n] (pos : 1 ≤ a) (bound : 2*(a+3) < n) :
    Realizes (Circulant n (Finset.Icc a (a+3))) (Multiset.replicate n 4) := by
  let S := Finset.Icc a (a+3)
  let G := Circulant n S
  let u : Fin n := a
  let v : Fin n := (2*a+3 : ℕ)
  let w : Fin n := (a+2 : ℕ)
  have short : Short n S := by
    intro d hd
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    omega
  have eq1 : s((0 : Fin n),u) = stepEdge 0 a := by simp [u,stepEdge]
  have eq2 : s(u,v) = stepEdge u (a+3) := by simp [stepEdge,u,v,two_mul,add_assoc]
  have eq3 : s(v,w) = stepEdge w (a+1) := by
    rw [Sym2.eq_swap (a := v) (b := w)]
    unfold stepEdge
    congr 1
    change ((_ : ℕ) : Fin n) = ((a+2 : ℕ) : Fin n) + ((a+1 : ℕ) : Fin n)
    rw [← Nat.cast_add, show 2*a+3 = (a+2)+(a+1) by omega]
  have eq4 : s(w,(0 : Fin n)) = stepEdge 0 (a+2) := by simp [w,stepEdge]
  have adj (x y p : Fin n) (d : ℕ) (hd : d ∈ S) (eq : s(x,y) = stepEdge p d) : G.Adj x y :=
    (circulant_edge_iff short _).mpr ⟨d,hd,p,eq⟩
  let p : G.Walk 0 0 :=
    .cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq1)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq2)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq3)
    (.cons (adj _ _ _ _ (Finset.mem_Icc.mpr (by omega)) eq4) .nil)))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have uv : u.val = a := Nat.mod_eq_of_lt (by omega)
    have vv : v.val = 2*a+3 := Nat.mod_eq_of_lt (by omega)
    have wv : w.val = a+2 := Nat.mod_eq_of_lt (by omega)
    simp [p, Fin.ext_iff,uv,vv,wv]
    omega
  let c : Cycle G := ⟨0,p,hc⟩
  let o := fun d : ℕ => if d = a+3 then u else if d = a+1 then w else 0
  apply develop short c o
  intro e
  change e ∈ [s(0,u),s(u,v),s(v,w),s(w,0)] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false, eq1,eq2,eq3,eq4]
  constructor
  · rintro (rfl|rfl|rfl|rfl)
    · exact ⟨a,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+3,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+1,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
    · exact ⟨a+2,Finset.mem_Icc.mpr (by omega),by simp [o]⟩
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hd
    rcases (show d=a ∨ d=a+3 ∨ d=a+1 ∨ d=a+2 by omega) with rfl|rfl|rfl|rfl <;> simp [o]

end TwoHams
end

/- PrimeComplements -/
section
open SimpleGraph

namespace TwoHams

theorem square_blocks {n : ℕ} [NeZero n] (b q : ℕ) (room : 2*(b+4*q) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+4*q))) (rep (q*n) 4) := by
  induction q with
  | zero =>
    have empty : Finset.Icc (b+1) (b+4*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ q ih =>
    have rest := ih (by omega)
    let lo := b+4*q+1
    have sq := consecutive_quads (n := n) (a := lo) (by dsimp [lo]; omega) (by dsimp [lo]; omega)
    have union : Finset.Icc (b+1) (b+4*q) ∪ Finset.Icc lo (lo+3) =
        Finset.Icc (b+1) (b+4*(q+1)) := by ext d; simp [lo]; omega
    have short : Short n (Finset.Icc (b+1) (b+4*(q+1))) := by
      intro d hd; obtain ⟨_,_⟩ := Finset.mem_Icc.mp hd; omega
    have disj : Disjoint (Finset.Icc (b+1) (b+4*q)) (Finset.Icc lo (lo+3)) := by
      rw [Finset.disjoint_left]
      intro d h h'
      have := (Finset.mem_Icc.mp h).2
      have := (Finset.mem_Icc.mp h').1
      dsimp [lo] at this
      omega
    have both := join_jumps (union.symm ▸ short) disj rest sq
    rw [union] at both
    rw [show (q+1)*n = q*n+n by ring, rep, Multiset.replicate_add]
    exact both

end TwoHams
end

/- TrianglePairTails -/
section
open SimpleGraph

namespace TwoHams

theorem even_interval_hams {n : ℕ} [NeZero n] (pairs : ConsecutivePairs n)
    (b t : ℕ) (room : 2*(b+2*t) < n) :
    Realizes (Circulant n (Finset.Icc (b+1) (b+2*t))) (rep (2*t) n) := by
  induction t with
  | zero =>
    have empty : Finset.Icc (b+1) (b+2*0) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    simpa [empty,rep] using coprime_hams (n := n) ∅ (by simp [Short]) (by simp)
  | succ t ih =>
    let d := b+2*t+1
    let A := Finset.Icc (b+1) (b+2*t)
    have split : A ∪ {d,d+1} = Finset.Icc (b+1) (b+2*(t+1)) := by
      ext x
      simp only [A,d,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton,Finset.mem_Icc]
      omega
    have short : Short n (A ∪ {d,d+1}) := by
      rw [split]
      intro x hx
      obtain ⟨_,_⟩ := Finset.mem_Icc.mp hx
      omega
    have disj : Disjoint A {d,d+1} := by
      rw [Finset.disjoint_left]
      intro x hx hi
      have := (Finset.mem_Icc.mp hx).2
      simp only [d,Finset.mem_insert,Finset.mem_singleton] at hi
      omega
    have both := join_jumps short disj (ih (by omega))
      (pairs d (by dsimp [d]; omega) (by dsimp [d]; omega))
    rw [split] at both
    simpa only [rep,← Multiset.replicate_add,Nat.mul_succ] using both

end TwoHams
end

/- FoldedBlock -/
section
open SimpleGraph

namespace TwoHams

def blockStep (k a b : ℕ) : Prop :=
  a+2 = b ∨ (a+1 = b ∧ (a = 0 ∨ b+1 = k))

def blockGraph (k : ℕ) : SimpleGraph (Fin k) where
  Adj a b := blockStep k a.val b.val ∨ blockStep k b.val a.val
  symm.symm _ _ := Or.symm
  loopless := ⟨fun a h => by simp [blockStep] at h⟩

private def foldIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨if 2*i.val < k then 2*i.val else 2*k-1-2*i.val, by
    have := i.isLt
    split <;> omega⟩

private theorem fold_injective {k : ℕ} : Function.Injective (@foldIndex k) := by
  intro i j e
  have h := congrArg Fin.val e
  dsimp only [foldIndex] at h
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split at h <;> split at h <;> omega

noncomputable def blockIso (k : ℕ) (hk : 3 ≤ k) : cycleGraph k ≃g blockGraph k where
  toEquiv := Equiv.ofBijective foldIndex (Finite.injective_iff_bijective.mp fold_injective)
  map_rel_iff' := by
    let : NeZero k := ⟨by omega⟩
    intro i j
    change (blockStep k (foldIndex i).val (foldIndex j).val ∨
      blockStep k (foldIndex j).val (foldIndex i).val) ↔ _
    rw [cycleGraph_adj']
    have hi := i.isLt
    have hj := j.isLt
    simp only [foldIndex,blockStep]
    rcases lt_trichotomy i j with h | rfl | h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : i.val < j.val := h
      split_ifs <;> omega
    · simp
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : j.val < i.val := h
      split_ifs <;> omega

theorem folded_block_cycle (k : ℕ) (hk : 3 ≤ k) : Realizes (blockGraph k) {k} := by
  obtain ⟨a,rfl⟩ : ∃ a, k = a+3 := ⟨k-3,by omega⟩
  let n := a+3
  have sh : 0 < 1 ∧ 2*1 < n := by dsimp [n]; omega
  have one := single_ham sh (Nat.coprime_one_left n)
  have eq : Circulant n {1} = cycleGraph n := by
    ext i j
    change (i ≠ j ∧ ((i-j).val ∈ ({1} : Finset ℕ) ∨ (j-i).val ∈ ({1} : Finset ℕ))) ↔ _
    rw [cycleGraph_adj']
    simp only [Finset.mem_singleton]
    constructor
    · exact And.right
    · intro h
      exact ⟨fun e => by subst j; simp at h,h⟩
  rw [eq] at one
  exact relabel (blockIso n hk) one

end TwoHams
end

/- EvenPrism -/
section
open SimpleGraph
namespace TwoHams.Prism
private def slot (m i : ℕ) := i/2 + if i%4=0 ∨ i%4=3 then 0 else m

private noncomputable def perm (m : ℕ) : Fin (2*m) ≃ Fin (2*m) :=
  Equiv.ofBijective (fun i => ⟨slot m i.val,by have := i.isLt; unfold slot; split <;> omega⟩)
    (Finite.injective_iff_bijective.mp (by
      intro i j eq
      have h := congrArg Fin.val eq
      change slot m i.val=slot m j.val at h
      apply Fin.ext
      have := i.isLt
      have := j.isLt
      unfold slot at h
      split_ifs at h <;> omega))

private def mate (m x : ℕ) :=
  if x=0 then m-1 else if x=m-1 then 0 else if x=m then 2*m-1 else
    if x=2*m-1 then m else if x < m then x+m else x-m

def matching {m : ℕ} (hm : 3 ≤ m) : (completeGraph (Fin (2*m))).Subgraph where
  verts := Set.univ
  Adj x y := mate m x.val=y.val
  adj_sub := by
    rintro x _ h rfl
    have := x.isLt
    unfold mate at h
    split_ifs at h <;> omega
  edge_vert := by simp
  symm := ⟨by
    intro x y h
    have := x.isLt
    have := y.isLt
    unfold mate at *
    split_ifs at * <;> omega⟩

theorem perfect {m : ℕ} (hm : 3 ≤ m) : (matching hm).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  intro x
  have := x.isLt
  exact ⟨⟨mate m x.val,by unfold mate; split_ifs <;> omega⟩,rfl,fun y h => Fin.ext (show mate m x.val=y.val from h).symm⟩

private theorem adj_top {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) (u v : Fin (2*m)) :
    (Circulant (2*m) {m-1,m}).Adj u v ↔
    u.val+m-1=v.val ∨ v.val+m-1=u.val ∨ u.val+m=v.val ∨ v.val+m=u.val ∨
    u.val+m+1=v.val ∨ v.val+m+1=u.val := by
  change (u≠v ∧ ((u-v).val ∈ ({m-1,m} : Finset ℕ) ∨ (v-u).val ∈ ({m-1,m} : Finset ℕ))) ↔ _
  simp only [Finset.mem_insert,Finset.mem_singleton,ne_eq,Fin.ext_iff]
  have := u.isLt
  have := v.isLt
  rcases lt_or_ge u v with lt|le
  · rw [Fin.coe_sub_iff_lt.mpr lt,Fin.coe_sub_iff_le.mpr lt.le]
    have : u.val < v.val := lt
    omega
  · rcases lt_or_eq_of_le le with lt|rfl
    · rw [Fin.coe_sub_iff_le.mpr lt.le,Fin.coe_sub_iff_lt.mpr lt]
      have : v.val < u.val := lt
      omega
    · simp; omega

theorem incl {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    (matching hm).spanningCoe ≤ Circulant (2*m) {m-1,m} := by
  intro x y h
  rw [adj_top hm]
  change mate m x.val=y.val at h
  unfold mate at h
  split_ifs at h <;> omega

set_option maxHeartbeats 3000000 in
theorem hamilton {m : ℕ} [NeZero (2*m)] (hm : 3 ≤ m) :
    Realizes (Circulant (2*m) {m-1,m} \ (matching hm).spanningCoe) {2*m} := by
  apply relabel _ (folded_block_cycle (2*m) (by omega))
  refine {toEquiv := perm m, map_rel_iff' := ?_}
  intro i j
  change ((Circulant (2*m) {m-1,m}).Adj (perm m i) (perm m j) ∧
    ¬mate m (slot m i.val)=slot m j.val) ↔ blockStep (2*m) i.val j.val ∨ blockStep (2*m) j.val i.val
  rw [adj_top hm]
  change ((slot m i.val+m-1=slot m j.val ∨ slot m j.val+m-1=slot m i.val ∨
    slot m i.val+m=slot m j.val ∨ slot m j.val+m=slot m i.val ∨
    slot m i.val+m+1=slot m j.val ∨ slot m j.val+m+1=slot m i.val) ∧ _) ↔ _
  have := i.isLt
  have := j.isLt
  unfold slot mate blockStep
  split_ifs <;> omega

end TwoHams.Prism
end

/- CycleColoring -/
section
open SimpleGraph AlspachConjecture

namespace TwoHams

theorem connected_two_regular {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
    (G : SimpleGraph X) (conn : ∀ x y, G.Reachable x y)
    (degree : ∀ x, (G.neighborSet x).ncard=2) : Realizes G {Fintype.card X} := by
  classical
  let x : X := Classical.choice inferInstance
  let cc := G.connectedComponentMk x
  have all (y : X) : y ∈ cc.supp := Quot.sound (conn y x)
  have cyc : G.IsCycles := fun {y} _ => degree y
  obtain ⟨p,hp,verts⟩ := cyc.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp (all x)
    (Set.nonempty_of_ncard_ne_zero (by rw [degree]; decide))
  have edge (e : Sym2 X) : e ∈ p.edges ↔ e ∈ G.edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      rw [← Walk.adj_toSubgraph_iff_mem_edges]
      exact hp.adj_toSubgraph_iff_of_isCycles cyc (verts ▸ all a) b
  have ef : p.edges.toFinset=G.edgeFinset := by ext e; simpa using edge e
  have card := congrArg Finset.card ef
  rw [List.toFinset_card_of_nodup hp.edges_nodup,Walk.length_edges] at card
  have hand := G.sum_degrees_eq_twice_card_edges
  have deg (v : X) : G.degree v=2 := by
    rw [← card_neighborSet_eq_degree,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]; exact degree v
  simp only [deg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hand
  change Fintype.card X * 2 = 2 * G.edgeFinset.card at hand
  let c : Cycle G := ⟨x,p,hp⟩
  refine ⟨{c},?_,?_⟩
  · intro e he
    have h : e ∈ c.edges := (edge e).mpr (mem_edgeFinset.mp he)
    change (Multiset.filter _ {c}).card=1
    rw [Multiset.filter_singleton,if_pos h,Multiset.card_singleton]
  · simp only [lengths,Multiset.map_singleton,Multiset.singleton_inj]
    change p.length=Fintype.card X
    omega

namespace Cayley

variable {X : Type*}

def OneOrbit (a : Equiv.Perm X) : Prop :=
  ∀ (P : X → Prop), (∀ x, P x ↔ P (a x)) → ∀ x y, P x ↔ P y

theorem OneOrbit.forward [Finite X] {a : Equiv.Perm X} (o : OneOrbit a)
    {P : X → Prop} (step : ∀ x, P x → P (a x)) {x : X} (start : P x) (y : X) : P y := by
  let f (z : Subtype P) : Subtype P := ⟨a z.val,step _ z.property⟩
  have inj : Function.Injective f := fun _ _ h => Subtype.ext (a.injective (congrArg Subtype.val h))
  have rev (z : X) (h : P (a z)) : P z := by
    obtain ⟨v,eq⟩ := (Finite.injective_iff_surjective.mp inj) ⟨a z,h⟩
    exact a.injective (congrArg Subtype.val eq) ▸ v.property
  exact (o P (fun z => ⟨step z,rev z⟩) x y).mp start

theorem OneOrbit.symm {a : Equiv.Perm X} (o : OneOrbit a) : OneOrbit a.symm :=
  fun P s => o P (fun x => by simpa using (s (a x)).symm)

def bit (b : Bool) := if b then 1 else 0

structure Coloring (a b : Equiv.Perm X) where
  ca : X → Bool
  cb : X → Bool
  degree : ∀ x, bit (ca x)+bit (ca (a.symm x))+bit (cb x)+bit (cb (b.symm x))=2
  spans : ∀ (k : Bool) (P : X → Prop), (∀ x, ca x=k → (P x ↔ P (a x))) →
    (∀ x, cb x=k → (P x ↔ P (b x))) → ∀ x y, P x ↔ P y

end Cayley
end TwoHams
end

/- SheetLift -/
section
namespace TwoHams.Cayley

variable {Y : Type*}

def incoming (r : ℕ) (tw : Equiv.Perm Y) (h : ℕ → Y → Bool) (i : ℕ) (y : Y) :=
  if i=0 then h (r-1) (tw.symm y) else h (i-1) y

structure Sheet (r : ℕ) (u tw : Equiv.Perm Y) where
  h : ℕ → Y → Bool
  v : ℕ → Y → Bool
  degree : ∀ i < r, ∀ y, bit (h i y)+bit (incoming r tw h i y)+bit (v i y)+bit (v i (u.symm y))=2
  seam : ∀ k, ∃ y, h (r-1) y=k
  spans : ∀ k (P : ℕ → Y → Prop),
    (∀ i y, i+1<r → h i y=k → (P i y ↔ P (i+1) y)) →
    (∀ y, h (r-1) y=k → (P (r-1) y ↔ P 0 (tw y))) →
    (∀ i<r, ∀ y, v i y=k → (P i y ↔ P i (u y))) →
    ∀ i<r, ∀ j<r, ∀ x y, P i x ↔ P j y

theorem Sheet.extend [Finite Y] {r : ℕ} {u tw : Equiv.Perm Y} (S : Sheet r u tw)
    (hr : 0<r) (orbit : OneOrbit u) :
    ∃ T : Sheet (r+2) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  let cut := S.h (r-1)
  let H i y := if i<r then S.h i y else if i=r then cut (u y) else cut y
  let V i y := if i<r then S.v i y else !(cut (u y))
  have balance (i) (hi : i<r+2) (y) :
      bit (H i y)+bit (incoming (r+2) tw H i y)+bit (V i y)+bit (V i (u.symm y))=2 := by
    by_cases old : i<r
    · have prev : incoming (r+2) tw H i y = incoming r tw S.h i y := by
        unfold incoming
        split
        · simp [H,cut]
        · simp [H,show i-1<r by omega]
      simpa only [H,V,if_pos old,prev] using S.degree i old y
    · rcases (show i=r ∨ i=r+1 by omega) with e|e
      · subst i
        simp [H,V,incoming,show r≠0 by omega,show r-1<r by omega,show S.h (r-1) = cut from rfl]
        cases cut (u y) <;> cases cut y <;> decide
      · subst i
        simp [H,V,incoming]
        cases cut (u y) <;> cases cut y <;> decide
  refine ⟨⟨H,V,balance,?_,?_⟩,fun i hi y => if_pos hi⟩
  · simpa [H,cut] using S.seam
  · intro k P hor wrap ver
    have anchor (y) (hy : cut y=k) : P (r-1) y ↔ P r y := by
      have := hor (r-1) y (by omega) (by simpa [H,show r-1<r by omega] using hy)
      simpa [show r-1+1=r by omega] using this
    have cross (y) (hy : cut (u y)=k) : P r y ↔ P (r+1) y :=
      hor r y (by omega) (by simpa [H] using hy)
    have rails (i) (hi : i=r ∨ i=r+1) (y) (c : cut (u y) ≠ k) : P i y ↔ P i (u y) :=
      ver i (by omega) y (by
        simp only [V,if_neg (show ¬ i<r by omega)]
        cases k <;> cases h : cut (u y) <;> simp_all)
    obtain ⟨z,hz⟩ := S.seam k
    change cut z=k at hz
    have parallel (y) : P r y ↔ P (r+1) y := by
      let E (v : Y) := P r v ↔ P (r+1) v
      have back (v) (eq : E v) : E (u.symm v) := by
        by_cases c : cut (u (u.symm v))=k
        · exact cross _ c
        · have l := rails r (Or.inl rfl) (u.symm v) c
          have rr := rails (r+1) (Or.inr rfl) (u.symm v) c
          simp only [Equiv.apply_symm_apply] at l rr
          exact l.trans (eq.trans rr.symm)
      exact orbit.symm.forward back (x:=u.symm z) (cross _ (by simpa using hz)) y
    have old (i) (hi : i<r) (y) : P i y ↔ P 0 z := by
      apply S.spans k P _ _ _ i hi 0 hr y z
      · intro j v hj c
        exact hor j v (by omega) (by simpa [H,show j<r by omega] using c)
      · intro v c
        have right := wrap v (by simpa [H,cut] using c)
        exact (anchor v c).trans ((parallel v).trans (by simpa using right))
      · intro j hj v c
        exact ver j (by omega) v (by simpa [V,hj] using c)
    have inner (y) : P r y ↔ P 0 z := by
      let E (v : Y) := P r v ↔ P 0 z
      have advance (v) (eq : E v) : E (u v) := by
        by_cases c : cut (u v)=k
        · exact (anchor _ c).symm.trans (old _ (by omega) _)
        · exact (rails r (Or.inl rfl) v c).symm.trans eq
      exact orbit.forward advance ((anchor z hz).symm.trans (old _ (by omega) z)) y
    have all (i) (hi : i<r+2) (y) : P i y ↔ P 0 z := by
      by_cases low : i<r
      · exact old i low y
      · rcases (show i=r ∨ i=r+1 by omega) with rfl|rfl
        · exact inner y
        · exact (parallel y).symm.trans (inner y)
    intro i hi j hj x y
    exact (all i hi x).trans (all j hj y).symm

end TwoHams.Cayley
end

/- CyclicLayers -/
section
namespace TwoHams.Cayley

variable {X : Type*}

def layer (r : ℕ) (hr : 0<r) (tw : Equiv.Perm X) : Equiv.Perm (Fin r × X) where
  toFun p := if h : p.1.val+1<r then (⟨p.1.val+1,h⟩,p.2) else (⟨0,hr⟩,tw p.2)
  invFun p := if h : 0<p.1.val then (⟨p.1.val-1,by omega⟩,p.2) else (⟨r-1,by omega⟩,tw.symm p.2)
  left_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : i+1<r
    · simp [h]
    · simp [h,show r-1=i by omega]
  right_inv := by
    rintro ⟨⟨i,hi⟩,x⟩
    by_cases h : 0 < i
    · simp [h,show i-1+1=i by omega,hi]
    · simp [show r-1+1=r by omega,show i=0 by omega]

def along (r : ℕ) (u : Equiv.Perm X) : Equiv.Perm (Fin r × X) := Equiv.prodCongr (Equiv.refl _) u

theorem layer_oneOrbit {r : ℕ} (hr : 0<r) {tw : Equiv.Perm X} (orb : OneOrbit tw) :
    OneOrbit (layer r hr tw) := by
  intro P step
  let z : Fin r := ⟨0,hr⟩
  have row (i : ℕ) (hi : i<r) (x : X) : P (⟨i,hi⟩,x) ↔ P (z,x) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have e := step (⟨i,by omega⟩,x)
      simpa only [layer,Equiv.coe_fn_mk,dif_pos hi] using e.symm.trans (ih (by omega))
  have s (x : X) : P (z,x) ↔ P (z,tw x) := by
    have e := step (⟨r-1,by omega⟩,x)
    simpa [layer,show r-1+1=r by omega,z] using (row _ (by omega) x).symm.trans e
  rintro ⟨i,x⟩ ⟨j,y⟩
  exact (row _ i.isLt x).trans ((orb _ s x y).trans (row _ j.isLt y).symm)

def Sheet.coloring {r : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw) :
    Coloring (layer r hr tw) (along r u) := by
  refine ⟨fun p => S.h p.1.val p.2,fun p => S.v p.1.val p.2,?_,?_⟩
  · rintro ⟨⟨i,hi⟩,x⟩
    have e := S.degree i hi x
    by_cases h : i=0
    · subst i
      simpa [layer,along,incoming] using e
    · simpa [layer,along,incoming,h,show 0 < i by omega] using e
  · intro k P hor ver
    let Q i x := ∀ hi : i<r, P (⟨i,hi⟩,x)
    have iffQ (i) (hi : i<r) (x) : Q i x ↔ P (⟨i,hi⟩,x) := ⟨fun e => e hi,fun e _ => e⟩
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply (iffQ _ i.isLt x).symm.trans
    apply Iff.trans _ (iffQ _ j.isLt y)
    apply S.spans k Q _ _ _ _ i.isLt _ j.isLt x y
    · intro t x ht col
      rw [iffQ _ (by omega),iffQ _ ht]
      simpa [layer,ht] using hor (⟨t,by omega⟩,x) col
    · intro x col
      rw [iffQ _ (by omega),iffQ _ hr]
      simpa [layer,show r-1+1=r by omega] using hor (⟨r-1,by omega⟩,x) col
    · intro t ht x col
      rw [iffQ _ ht,iffQ _ ht]
      exact ver (⟨t,ht⟩,x) col

theorem Sheet.more [Finite X] {r s : ℕ} (hr : 0<r) {u tw : Equiv.Perm X} (S : Sheet r u tw)
    (orbit : OneOrbit u) (how : s=r+2*((s-r)/2)) :
    ∃ T : Sheet s u tw, ∀ i<r, ∀ y, T.v i y=S.v i y := by
  suffices ∀ k, ∃ T : Sheet (r+2*k) u tw, ∀ i<r, ∀ y, T.v i y=S.v i y by
    exact how.symm ▸ this ((s-r)/2)
  intro k
  induction k with
  | zero => exact ⟨S,fun _ _ _ => rfl⟩
  | succ k ih =>
    obtain ⟨T,hT⟩ := ih
    obtain ⟨U,hU⟩ := T.extend (by omega) orbit
    exact ⟨U,fun i hi y => (hU i (by omega) y).trans (hT i hi y)⟩

def Coloring.single {a b : Equiv.Perm X} (C : Coloring a b) (seam : ∀ k, ∃ x, C.ca x=k) :
    Sheet 1 b a where
  h _ := C.ca
  v _ := C.cb
  degree i hi x := by
    have e : i=0 := by omega
    simpa [e,incoming] using C.degree x
  seam := seam
  spans k P _ wrap ver i hi j hj x y := by
    have ei : i=0 := by omega
    have ej : j=0 := by omega
    subst i j
    exact C.spans k (P 0) wrap (ver 0 (by decide)) x y

def Coloring.swap {a b : Equiv.Perm X} (C : Coloring a b) : Coloring b a where
  ca := C.cb
  cb := C.ca
  degree x := by have := C.degree x; omega
  spans k P v h := C.spans k P h v

end TwoHams.Cayley
end

/- CoreSwitch -/
section
namespace TwoHams.Cayley

variable {X : Type*} [Finite X] [DecidableEq X]

private theorem switch_connected (a b : Equiv.Perm X) (orb : OneOrbit a) (x : X)
    (P : X → Prop) (hor : ∀ y, y ≠ x → y ≠ b x → (P y ↔ P (a y)))
    (link : P x ↔ P (b x)) (y z : X) : P y ↔ P z := by
  let E v := P v ↔ P x
  have back (v : X) (hv : E v) : E (a.symm v) := by
    by_cases e : a.symm v = x
    · exact e ▸ Iff.rfl
    by_cases f : a.symm v = b x
    · exact f ▸ link.symm
    have h := hor _ e f
    simpa using h.trans (by simpa using hv : P (a (a.symm v)) ↔ P x)
  exact (orb.symm.forward back (x:=x) Iff.rfl y).trans (orb.symm.forward back (x:=x) Iff.rfl z).symm

end TwoHams.Cayley
end

/- LayerTransport -/
section
namespace TwoHams.Cayley

variable {X Y : Type*}

def Coloring.pull {a b : Equiv.Perm X} {u v : Equiv.Perm Y} (C : Coloring u v) (f : X ≃ Y)
    (ha : ∀ x, f (a x)=u (f x)) (hb : ∀ x, f (b x)=v (f x)) : Coloring a b where
  ca x := C.ca (f x)
  cb x := C.cb (f x)
  degree x := by
    have back (g : Equiv.Perm X) (w : Equiv.Perm Y) (h : ∀ y, f (g y)=w (f y)) :
        f (g.symm x)=w.symm (f x) := by
      apply w.injective
      simpa using (h (g.symm x)).symm
    simpa [back a u ha,back b v hb] using C.degree (f x)
  spans k P h v' x y := by
    let Q y := P (f.symm y)
    have step (g : Equiv.Perm X) (w : Equiv.Perm Y) (c : Y → Bool)
        (eq : ∀ y, f (g y)=w (f y)) (s : ∀ y, c (f y)=k → (P y ↔ P (g y))) (z : Y)
        (hz : c z=k) : Q z ↔ Q (w z) := by
      obtain ⟨t,rfl⟩ := f.surjective z
      simpa [Q,← eq] using s t hz
    simpa [Q] using C.spans k Q (step a u C.ca ha h) (step b v C.cb hb v') (f x) (f y)

def Coloring.toSheet {r : ℕ} (hr : 0<r) {tw u : Equiv.Perm X}
    (C : Coloring (layer r hr tw) (along r u))
    (seam : ∀ k, ∃ x, C.ca (⟨r-1,by omega⟩,x)=k) : Sheet r u tw where
  h i x := if h : i<r then C.ca (⟨i,h⟩,x) else false
  v i x := if h : i<r then C.cb (⟨i,h⟩,x) else false
  degree i hi x := by
    have d := C.degree (⟨i,hi⟩,x)
    by_cases e : i=0
    · subst i
      simpa [layer,along,incoming,hr,show r-1<r by omega] using d
    · simpa [layer,along,incoming,hi,e,show 0 < i by omega,show i-1<r by omega] using d
  seam := by simpa [show r-1<r by omega] using seam
  spans k P h wrap v i hi j hj x y := by
    apply C.spans k (fun p => P p.1.val p.2) _ _ (⟨i,hi⟩,x) (⟨j,hj⟩,y)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      by_cases e : i+1<r
      · simpa [layer,e] using h i z e (by simpa [hi] using col)
      · have last : i=r-1 := by omega
        subst i
        simpa [layer,e] using wrap z (by simpa [hi] using col)
    · rintro ⟨⟨i,hi⟩,z⟩ col
      exact v i hi z (by simpa [hi] using col)

end TwoHams.Cayley
end

/- TorusBase -/
section
namespace TwoHams.Cayley

variable {X : Type*}

private def flip {r s : ℕ} : (Fin s × Fin r × X) ≃ (Fin r × Fin s × X) where
  toFun p := (p.2.1,p.1,p.2.2)
  invFun p := (p.2.1,p.1,p.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transpose_first {r s : ℕ} (hs : 0<s) (b : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (layer s hs (along r b) p)=along r (layer s hs b) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : i.val+1<s <;> simp [flip,layer,along,h]

private theorem transpose_second {r s : ℕ} (hr : 0<r) (a : Equiv.Perm X) (p : Fin s × Fin r × X) :
    flip (along s (layer r hr a) p)=layer r hr (along s a) (flip p) := by
  rcases p with ⟨i,j,x⟩
  by_cases h : j.val+1<r <;> simp [flip,layer,along,h]

end TwoHams.Cayley
end

/- LayerCoordinates -/
section
namespace TwoHams.Cayley

open Fin.NatCast

def move {n : ℕ} [NeZero n] (d : ℕ) : Equiv.Perm (Fin n) where
  toFun x := x+(d : Fin n)
  invFun x := x-(d : Fin n)
  left_inv _ := add_sub_cancel_right ..
  right_inv _ := sub_add_cancel ..

theorem move_oneOrbit {n d : ℕ} [NeZero n] (hd : d.Coprime n) : OneOrbit (move (n:=n) d) := by
  have inj : Function.Injective (fun x : Fin n => (d : Fin n)*x) := by
    intro x y he
    have mod : d*x.val ≡ d*y.val [MOD n] := by simpa [Nat.ModEq,Fin.val_mul] using congrArg Fin.val he
    exact Fin.ext ((mod.cancel_left_of_coprime hd.symm).eq_of_lt_of_lt x.isLt y.isLt)
  intro P step
  have atNat (i : ℕ) : P ((d : Fin n)*(i : Fin n)) ↔ P 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      simpa [move,mul_add] using (step ((d : Fin n)*(i : Fin n))).symm.trans ih
  have atFin (x : Fin n) : P x ↔ P 0 := by
    obtain ⟨y,rfl⟩ := (Finite.injective_iff_surjective.mp inj) x
    simpa using atNat y.val
  intro x y
  exact (atFin x).trans (atFin y).symm

theorem coordinate_equiv {n r s m a b d : ℕ} [NeZero n] [NeZero m] (hr : 0<r) (hs : 0<s)
    (order : r*s*m=n) (da : s*a=d) (db : r*b=d+1) :
    ∃ f : (Fin s × Fin r × Fin m) ≃ Fin n,
      (∀ p, f (layer s hs (along r (move b)) p)=move (d+1) (f p)) ∧
      (∀ p, f (along s (layer r hr (move a)) p)=move d (f p)) := by
  let scale (z : Fin m) : Fin n := ((r*s*z.val : ℕ) : Fin n)
  have scale_add (z : Fin m) (v : ℕ) : scale (z+(v : Fin m))=scale z+((r*s*v : ℕ) : Fin n) := by
    have mod : (move v z).val ≡ z.val+v [MOD m] := by simp [move,Fin.val_add,Nat.ModEq]
    have cong := mod.mul_left' (r*s)
    rw [order] at cong
    unfold scale
    rw [← Nat.cast_add,← Nat.mul_add]
    exact Fin.ext cong
  have cm (u v : ℕ) : ((u*v : ℕ) : Fin n)=(u : Fin n)*(v : Fin n) := by
    apply Fin.ext
    simp [Fin.val_mul]
  let F (p : Fin s × Fin r × Fin m) : Fin n := (p.1.val : Fin n)*↑(d+1) +
    (p.2.1.val : Fin n)*↑d + scale p.2.2
  have v (p) : F (layer s hs (along r (move b)) p)=move (d+1) (F p) := by
    rcases p with ⟨⟨j,hj⟩,i,z⟩
    by_cases h : j+1<s
    · simp [F,layer,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*b=(j+1)*(d+1) := by rw [← db,show j+1=s by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have u (p) : F (along s (layer r hr (move a)) p)=move d (F p) := by
    rcases p with ⟨j,⟨i,hi⟩,z⟩
    by_cases h : i+1<r
    · simp [F,layer,along,move,h]; simp only [add_mul,one_mul]; abel
    · have eq : r*s*a=(i+1)*d := by rw [← da,show i+1=r by omega]; ring
      simp [F,layer,along,h,move]
      rw [scale_add,eq]
      rw [cm]
      simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      abel
  have surj : Function.Surjective F := by
    let O (x : Fin n) := ∃ p, F p=x
    have step (x : Fin n) (mem : O x) : O (move 1 x) := by
      obtain ⟨p,rfl⟩ := mem
      let A := along s (layer r hr (move (n:=m) a))
      refine ⟨layer s hs (along r (move b)) (A.symm p),?_⟩
      have eq := u (A.symm p)
      change F (A (A.symm p))=move d (F (A.symm p)) at eq
      rw [Equiv.apply_symm_apply] at eq
      rw [v,eq]
      simp [move,add_assoc]
    let p : Fin s × Fin r × Fin m := (⟨0,hs⟩,⟨0,hr⟩,0)
    exact (move_oneOrbit (n:=n) (d:=1) (by simp)).forward step (x:=F p) ⟨p,rfl⟩
  have bij := (Fintype.bijective_iff_surjective_and_card F).mpr ⟨surj,by simp; nlinarith only [order]⟩
  exact ⟨Equiv.ofBijective F bij,v,u⟩

end TwoHams.Cayley
end

/- EvenCayleySeeds -/
section
namespace TwoHams.Cayley

private def edgeOK {X : Type*} [DecidableEq X] (a b : Equiv.Perm X) (h v : X → Bool)
    (k : Bool) (x y : X) : Bool :=
  (h x==k && a x==y) || (h y==k && a y==x) ||
  (v x==k && b x==y) || (v y==k && b y==x)

private def from_paths {X : Type*} [DecidableEq X] (a b : Equiv.Perm X)
    (h v : X → Bool) (path : Bool → Fin 12 → X)
    (degree : ∀ x, bit (h x)+bit (h (a.symm x))+bit (v x)+bit (v (b.symm x))=2)
    (onto : ∀ k x, ∃ i, path k i=x)
    (steps : ∀ k i, edgeOK a b h v k (path k i) (path k (i+1))) : Coloring a b where
  ca := h
  cb := v
  degree := degree
  spans k P hor ver x y := by
    obtain ⟨i,rfl⟩ := onto k x
    obtain ⟨j,rfl⟩ := onto k y
    apply move_oneOrbit (n:=12) (d:=1) (by decide) (fun i => P (path k i)) _ i j
    intro i
    change P (path k i) ↔ P (path k (i+1))
    have ok := steps k i
    simp only [edgeOK,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
    rcases ok with ((⟨c,e⟩|⟨c,e⟩)|⟨c,e⟩)|⟨c,e⟩
    · exact e ▸ hor _ c
    · exact (e ▸ hor _ c).symm
    · exact e ▸ ver _ c
    · exact (e ▸ ver _ c).symm

private theorem grow_core {X : Type*} [Finite X]
    {r₀ s₀ r s : ℕ} (rpos : 0 < r₀) (spos : 0 < s₀)
    (rhow : r=r₀+2*((r-r₀)/2)) (showS : s=s₀+2*((s-s₀)/2))
    {a b : Equiv.Perm X} (oa : OneOrbit a) (ob : OneOrbit b)
    (D : Coloring (layer r₀ rpos (along s₀ a)) (along r₀ (layer s₀ spos b)))
    (cm : ∀ k, ∃ y, D.ca (⟨r₀-1,by omega⟩,y)=k)
    (cross : ∀ k, ∃ i : Fin r₀, ∃ y, D.cb (i,⟨s₀-1,by omega⟩,y)=k) :
    Nonempty (Coloring (layer s (by omega) (along r b)) (along s (layer r (by omega) a))) := by
  obtain ⟨T,keep⟩ := (D.toSheet _ cm).more rpos (layer_oneOrbit _ ob) rhow
  let E := ((T.coloring (by omega)).swap).pull flip (transpose_first _ b) (transpose_second _ a)
  have seam (k) : ∃ p, E.ca (⟨s₀-1,by omega⟩,p)=k := by
    obtain ⟨i,y,h⟩ := cross k
    refine ⟨(⟨i.val,by have := i.isLt; omega⟩,y),?_⟩
    change T.v i.val (⟨s₀-1,by omega⟩,y)=k
    exact (keep _ i.isLt _).trans (by simpa [Coloring.toSheet] using h)
  obtain ⟨U,_⟩ := (E.toSheet _ seam).more spos (layer_oneOrbit _ oa) showS
  exact ⟨U.coloring (by omega)⟩

namespace Seed1

private abbrev X := Fin 4 × Fin 3 × Fin 1
private abbrev a := move (n:=1) 1
private abbrev A := layer 4 (by decide) (along 3 a)
private abbrev B := along 4 (layer 3 (by decide) a)
private def h (x : X) : Bool := (1337 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def v (x : X) : Bool := (2646 : ℕ).testBit ((x.1.val*3+x.2.1.val)*1+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(3,0,0),(2,0,0),(2,2,0),(2,1,0),(3,1,0),(3,2,0),(0,2,0),(1,2,0),(1,0,0),(1,1,0),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(2,0,0),(2,1,0),(1,1,0),(1,2,0),(2,2,0),(3,2,0),(3,0,0),(3,1,0),(0,1,0),(0,2,0)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 4 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=4) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 1, h (3,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 4, ∃ y : Fin 1, v (i,2,y)=k
    decide +kernel

end Seed1

namespace Seed2

private abbrev X := Fin 2 × Fin 3 × Fin 2
private abbrev a := move (n:=2) 1
private abbrev A := layer 2 (by decide) (along 3 a)
private abbrev B := along 2 (layer 3 (by decide) a)
private def h (x : X) : Bool := (2157 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def v (x : X) : Bool := (1446 : ℕ).testBit ((x.1.val*3+x.2.1.val)*2+x.2.2.val)
private def path0 : Fin 12 → X := ![(0,0,0),(1,0,1),(0,0,1),(0,2,0),(1,2,0),(0,2,1),(0,1,1),(1,1,0),(1,0,0),(1,2,1),(1,1,1),(0,1,0)]
private def path1 : Fin 12 → X := ![(0,0,0),(1,0,0),(0,0,1),(0,1,1),(1,1,1),(1,0,1),(1,2,0),(1,1,0),(0,1,0),(0,2,0),(1,2,1),(0,2,1)]

private def cols : Coloring A B := from_paths A B h v (fun k => if k then path1 else path0)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem extend {r s : ℕ} (re : Even r) (so : Odd s) (hr : 2 ≤ r) (hs : 3 ≤ s) :
    Nonempty (Coloring (layer s (by omega) (along r a)) (along s (layer r (by omega) a))) := by
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  apply grow_core (r₀:=2) (s₀:=3) (by decide) (by decide) (by omega) (by omega)
    (move_oneOrbit (by decide)) (move_oneOrbit (by decide)) cols
  · change ∀ k : Bool, ∃ y : Fin 3 × Fin 2, h (1,y)=k
    decide +kernel
  · change ∀ k : Bool, ∃ i : Fin 2, ∃ y : Fin 2, v (i,2,y)=k
    decide +kernel

end Seed2

end TwoHams.Cayley
end

/- EvenSheet -/
section
namespace TwoHams.Cayley
variable {X : Type*} [Finite X] [DecidableEq X]

private theorem cut_orbit {u : Equiv.Perm X} (o : OneOrbit u) (a : X)
    (P : X → Prop) (step : ∀ y, y≠a → (P y ↔ P (u y))) (x y : X) : P x ↔ P y := by
  let R (z : X) := P z ↔ P a
  have prev (z : X) (hz : R z) : R (u.symm z) := by
    by_cases e : u.symm z=a
    · exact e ▸ Iff.rfl
    · exact (step _ e).trans (by simpa using hz : P (u (u.symm z)) ↔ P a)
  exact (o.symm.forward prev (x:=a) Iff.rfl x).trans (o.symm.forward prev (x:=a) Iff.rfl y).symm

theorem sheet_two {u tw : Equiv.Perm X} (ou : OneOrbit u) (ot : OneOrbit tw)
    (x : X) (ne : x ≠ u x) (comm : tw (u x)=u (tw x)) (away : ∃ y, y≠x ∧ y≠u x) :
    ∃ S : Sheet 2 u tw, ∀ k, ∃ y, S.v 1 y=k := by
  let H (i : ℕ) (y : X) := if i=0 then true else !(decide (y=x ∨ y=u x))
  let V (i : ℕ) (y : X) := decide (y=if i=0 then tw x else x)
  have twPre (a y : X) : tw.symm y=a ↔ y=tw a := by
    rw [←tw.injective.eq_iff,tw.apply_symm_apply]
  have uPre (a y : X) : u.symm y=a ↔ y=u a := by
    rw [←u.injective.eq_iff,u.apply_symm_apply]
  refine ⟨⟨H,V,?_,?_,?_⟩,?_⟩
  · intro i hi y
    interval_cases i
    · simp only [H,V,incoming,if_true,if_false,show 2-1=1 by decide,one_ne_zero,
        twPre,uPre,comm,bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      have neq := tw.injective.ne ne
      rw [comm] at neq
      split_ifs <;> grind
    · simp only [H,V,incoming,one_ne_zero,if_false,show 1-1=0 by decide,if_true,uPre,
        bit,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split_ifs <;> grind
  · intro k
    cases k
    · exact ⟨x,by simp [H]⟩
    · obtain ⟨y,hy,hy'⟩ := away
      exact ⟨y,by simp [H,hy,hy']⟩
  · intro k P hor wrap ver i hi j hj y z
    cases k
    · have row (r : ℕ) (hr : r < 2) := cut_orbit ou (if r=0 then tw x else x) (P r)
        (fun t ht => ver r hr t (by simp [V,ht]))
      have link : P 1 x ↔ P 0 (tw x) := wrap x (by simp [H])
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 (tw x) := by
        interval_cases r
        · exact row 0 (by decide) t _
        · exact (row 1 (by decide) t x).trans link
      exact (all i hi y).trans (all j hj z).symm
    · have across (t : X) : P 0 t ↔ P 1 t := hor 0 t (by decide) rfl
      have along (t : X) (h : t≠x) (h' : t≠u x) : P 0 t ↔ P 0 (tw t) :=
        (across t).trans (wrap t (by simp [H,h,h']))
      have link : P 0 x ↔ P 0 (u x) :=
        (across x).trans ((ver 1 (by decide) x (by simp [V])).trans (across _).symm)
      have row := switch_connected tw u ot x (P 0) along link
      have all (r : ℕ) (hr : r < 2) (t : X) : P r t ↔ P 0 x := by
        interval_cases r
        · exact row t x
        · exact (across t).symm.trans (row t x)
      exact (all i hi y).trans (all j hj z).symm
  · intro k
    cases k
    · exact ⟨u x,by simpa [V] using ne.symm⟩
    · exact ⟨x,by simp [V]⟩

end TwoHams.Cayley
end

/- ColorRealization -/
section
open SimpleGraph

namespace TwoHams.Cayley

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X] {a b : Equiv.Perm X}

private def adjacentList (a b : Equiv.Perm X) (x : X) : List X := [a x,a.symm x,b x,b.symm x]

private def colored (C : Coloring a b) (k : Bool) := SimpleGraph.fromRel
  (fun x y => (a x=y ∧ C.ca x=k) ∨ (b x=y ∧ C.cb x=k))

private def adjacentColors (C : Coloring a b) (x : X) : List (X × Bool) :=
  [(a x,C.ca x),(a.symm x,C.ca (a.symm x)),(b x,C.cb x),(b.symm x,C.cb (b.symm x))]

omit [Fintype X] [DecidableEq X] [Nonempty X] in
private theorem color_iff (C : Coloring a b) (k : Bool) (x y : X)
    (uniq : (adjacentList a b x).Nodup) :
    (colored C k).Adj x y ↔ (y,k) ∈ adjacentColors C x := by
  have pre (f : Equiv.Perm X) : f y=x ↔ y=f.symm x := by rw [← f.injective.eq_iff (a:=y) (b:=f.symm x),Equiv.apply_symm_apply]
  have fixed (f : Equiv.Perm X) (h : f x ≠ f.symm x) : f x ≠ x := by
    intro e
    have inv : x=f.symm x := by simpa using congrArg f.symm e
    exact h (e.trans inv)
  simp [adjacentList] at uniq
  have fa := fixed a uniq.1.1
  have fb := fixed b uniq.2.2
  have ba : a.symm x ≠ x := by intro e; exact fa (by simpa using (congrArg a e).symm)
  have bb : b.symm x ≠ x := by intro e; exact fb (by simpa using (congrArg b e).symm)
  simp only [colored,fromRel_adj,pre,adjacentColors,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
  grind

private theorem color_cycle (C : Coloring a b) (unique : ∀ x, (adjacentList a b x).Nodup) (k : Bool) :
    Realizes (colored C k) {Fintype.card X} := by
  apply connected_two_regular
  · intro x y
    let G := colored C k
    have follow (v w : X) (e : G.Adj v w) : G.Reachable x v ↔ G.Reachable x w :=
      ⟨fun r => r.trans e.reachable,fun r => r.trans e.symm.reachable⟩
    apply (C.spans k (G.Reachable x) _ _ x y).mp Reachable.rfl
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
    · intro z hz
      apply follow
      rw [color_iff _ _ _ _ (unique z)]
      simp [adjacentColors,hz]
  · intro x
    let L := ((adjacentColors C x).filter (fun p => p.2==k)).map Prod.fst
    have nodup : L.Nodup := (unique x).sublist (List.filter_sublist.map Prod.fst)
    have eq : (colored C k).neighborSet x = (L.toFinset : Set X) := by
      ext y
      rw [mem_neighborSet,color_iff _ _ _ _ (unique x)]
      simp [L]
    have len : L.length=2 := by
      have d := C.degree x
      generalize ha : C.ca x=p at d ⊢
      dsimp [L,adjacentColors]
      rw [ha]
      cases p <;> cases h1 : C.ca (a.symm x) <;> cases h2 : C.cb x <;> cases h3 : C.cb (b.symm x) <;>
        cases k <;> simp_all [bit]
    rw [eq,Set.ncard_coe_finset,List.toFinset_card_of_nodup nodup,len]

theorem Coloring.realizes (C : Coloring a b) (G : SimpleGraph X)
    (unique : ∀ x, [a x,a.symm x,b x,b.symm x].Nodup)
    (covers : ∀ x y, G.Adj x y ↔ y ∈ [a x,a.symm x,b x,b.symm x]) :
    Realizes G (Multiset.replicate 2 (Fintype.card X)) := by
  have sub (k) : colored C k ≤ G := by
    intro x y h
    apply (covers x y).mpr
    change y ∈ (adjacentColors C x).map Prod.fst
    exact List.mem_map.mpr ⟨(y,k),(color_iff _ _ _ _ (unique x)).mp h,rfl⟩
  have result := join (sub false) (sub true) (a:=color_cycle C unique false) (b:=color_cycle C unique true)
  apply result
  intro e he
  induction e using Sym2.ind with
  | h x y =>
    change G.Adj x y at he
    change (colored C true).Adj x y ↔ ¬ (colored C false).Adj x y
    rw [color_iff _ _ _ _ (unique x),color_iff _ _ _ _ (unique x)]
    have u := unique x
    have h := (covers x y).mp he
    simp [adjacentColors] at u h ⊢
    grind

end TwoHams.Cayley
end

/- ConsecutiveHamilton -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams.Cayley

private theorem extraction {n d : ℕ} [NeZero n] (pos : 0<d) (room : 2*(d+1)<n)
    (C : Coloring (move (n:=n) (d+1)) (move d)) :
    Realizes (Circulant n {d,d+1}) (Multiset.replicate 2 n) := by
  let p : Fin n := (d : Fin n)
  let q : Fin n := ((d+1 : ℕ) : Fin n)
  have noOpp (a b : ℕ) (positive : 0<a+b) (bound : a+b<n) : (a : Fin n) ≠ -(b : Fin n) := by
    intro eq
    have e : ((a+b : ℕ) : Fin n)=0 := by push_cast; rw [eq,neg_add_cancel]
    have dv := Fin.natCast_eq_zero.mp e
    have := Nat.le_of_dvd positive dv
    omega
  have pq : p≠q := by
    intro e
    have ev := congrArg Fin.val e
    simp only [p,q,Fin.val_natCast,Nat.mod_eq_of_lt (show d<n by omega),Nat.mod_eq_of_lt (show d+1<n by omega)] at ev
    omega
  have unique (x : Fin n) : [x+q,x-q,x+p,x-p].Nodup := by
    have qq := noOpp (d+1) (d+1) (by omega) (by omega)
    have pp := noOpp d d (by omega) (by omega)
    have op := noOpp d (d+1) (by omega) (by omega)
    have oq := noOpp (d+1) d (by omega) (by omega)
    change q ≠ -q at qq
    change p ≠ -p at pp
    change p ≠ -q at op
    change q ≠ -p at oq
    simp [sub_eq_add_neg,qq,pp,oq,pq.symm,op.symm]
  have cover (x y : Fin n) : (Circulant n {d,d+1}).Adj x y ↔ y ∈ [x+q,x-q,x+p,x-p] := by
    have jump (z w : Fin n) (v : ℕ) (h : v<n) : (z-w).val=v ↔ z=w+(v : Fin n) := by
      rw [← show ((v : Fin n)).val=v from Nat.mod_eq_of_lt h,← Fin.ext_iff,sub_eq_iff_eq_add,add_comm,Fin.cast_val_eq_self]
    change (x≠y ∧ ((x-y).val ∈ ({d,d+1} : Finset ℕ) ∨ (y-x).val ∈ ({d,d+1} : Finset ℕ))) ↔ _
    simp only [Finset.mem_insert,Finset.mem_singleton,jump _ _ d (by omega),jump _ _ (d+1) (by omega),
      List.mem_cons,List.not_mem_nil,or_false,eq_sub_iff_add_eq]
    change (x≠y ∧ ((x=y+p ∨ x=y+q) ∨ (y=x+p ∨ y=x+q))) ↔ _
    have np : p≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd pos this; omega
    have nq : q≠0 := by intro e; have := Fin.natCast_eq_zero.mp e; have := Nat.le_of_dvd (by omega : 0<d+1) this; omega
    grind
  simpa only [Fintype.card_fin] using C.realizes (Circulant n {d,d+1}) unique cover

end TwoHams.Cayley
end

/- EvenConsecutive -/
section
namespace TwoHams.Cayley
open Fin.NatCast

private theorem small_move {m d : ℕ} [NeZero m] (small : m=1 ∨ m=2) (hd : d.Coprime m) :
    move (n:=m) d=move 1 := by
  apply Equiv.ext
  intro x
  change x+(d : Fin m) = x+((1 : ℕ) : Fin m)
  congr 1
  apply Fin.ext
  simp only [Fin.val_natCast]
  rcases small with rfl|rfl
  · omega
  · obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp hd
    omega

private theorem core_even_first {m r s a b : ℕ} [NeZero m] (re : Even r) (so : Odd s)
    (hr : 0 < r) (hs : 0 < s) (ua : a.Coprime m) (ub : b.Coprime m)
    (bound1 : m=1 → 4 ≤ r ∧ 3 ≤ s) (bound2 : m=2 → 3 ≤ s) :
    Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
  by_cases one : m=1
  · obtain ⟨br,bs⟩ := bound1 one
    rw [small_move (Or.inl one) ua,small_move (Or.inl one) ub]
    subst m
    exact Seed1.extend re so br bs
  by_cases two : m=2
  · have bs := bound2 two
    rw [small_move (Or.inr two) ua,small_move (Or.inr two) ub]
    subst m
    exact Seed2.extend re so (by obtain ⟨i,hi⟩ := re; omega) bs
  have large : 3 ≤ m := by have := NeZero.pos m; omega
  have nz : (0 : Fin m) ≠ move b 0 := by
    simp only [move,Equiv.coe_fn_mk,zero_add,ne_eq,eq_comm (a:=(0 : Fin m)),Fin.natCast_eq_zero]
    intro div
    have h := Nat.dvd_gcd div (dvd_refl m)
    rw [ub.gcd_eq_one] at h
    have := Nat.le_of_dvd Nat.zero_lt_one h
    omega
  have away : ∃ z : Fin m, z≠0 ∧ z≠move b 0 := by
    let S : Finset (Fin m) := {0,move b 0}
    have size : S.card < (Finset.univ : Finset (Fin m)).card := by
      have := Finset.card_insert_le (0 : Fin m) {move b 0}
      simpa [S] using (show (insert (0 : Fin m) {move b 0} : Finset (Fin m)).card < m by simp at this; omega)
    obtain ⟨z,_,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card size
    exact ⟨z,by simpa [S] using hz⟩
  obtain ⟨D,keep⟩ := sheet_two (move_oneOrbit ub) (move_oneOrbit ua) 0 nz
    (by simp [move,add_comm]) away
  obtain ⟨i,hi⟩ := re
  obtain ⟨j,hj⟩ := so
  obtain ⟨T,old⟩ := D.more (by decide) (move_oneOrbit ub) (s:=r) (by omega)
  let C := T.coloring hr
  have seam (k) : ∃ p, C.swap.ca p=k := by
    obtain ⟨z,h⟩ := keep k
    exact ⟨(⟨1,by omega⟩,z),(old 1 (by decide) _).trans h⟩
  obtain ⟨U,_⟩ := (C.swap.single seam).more (by decide)
    (layer_oneOrbit hr (move_oneOrbit ua)) (s:=s) (by omega)
  exact ⟨U.coloring hs⟩

theorem consecutive_hamilton_even {n : ℕ} [NeZero n] (even : Even n) : ConsecutivePairs n := by
  intro d pos room
  let r := (d+1).gcd n
  let s := d.gcd n
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ (by omega)
  have hs : 0 < s := Nat.gcd_pos_of_pos_left _ pos
  have rn : r ∣ n := Nat.gcd_dvd_right _ _
  have sn : s ∣ n := Nat.gcd_dvd_right _ _
  have rb : r ∣ d+1 := Nat.gcd_dvd_left _ _
  have sa : s ∣ d := Nat.gcd_dvd_left _ _
  have rs : r.Coprime s := Nat.Coprime.of_dvd rb sa (by simp [Nat.Coprime])
  obtain ⟨m,order⟩ := rs.mul_dvd_of_dvd_of_dvd rn sn
  have hm : 0 < m := by
    by_contra! eq
    have zero : m=0 := by omega
    rw [zero,Nat.mul_zero] at order
    omega
  let : NeZero m := ⟨by omega⟩
  let a := d/s
  let b := (d+1)/r
  have da : s*a=d := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel sa
  have db : r*b=d+1 := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel rb
  have ua : a.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hs).coprime_dvd_right (n:=m)
    change m ∣ n/s
    rw [order,show r*s*m=r*m*s by ring,Nat.mul_div_cancel _ hs]
    exact dvd_mul_left _ _
  have ub : b.Coprime m := by
    apply (Nat.coprime_div_gcd_div_gcd hr).coprime_dvd_right (n:=m)
    change m ∣ n/r
    rw [order,show r*s*m=s*m*r by ring,Nat.mul_div_cancel _ hr]
    exact dvd_mul_left _ _
  have rd : r ≤ d+1 := Nat.le_of_dvd (by omega) rb
  have sd : s ≤ d := Nat.le_of_dvd pos sa
  have rsm : r*s*m=n := order.symm
  have core : Nonempty (Coloring (layer s hs (along r (move (n:=m) b))) (along s (layer r hr (move a)))) := by
    have both : (Even r ∧ Odd s) ∨ (Odd r ∧ Even s) := by
      by_cases ed : Even d
      · have es : Even s := by
          exact even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed) (even_iff_two_dvd.mp even))
        have or' : Odd r := (show Odd (d+1) by obtain ⟨j,hj⟩ := ed; exact ⟨j,by omega⟩).of_dvd_nat rb
        exact Or.inr ⟨or',es⟩
      · have od := Nat.not_even_iff_odd.mp ed
        have ed' : Even (d+1) := by obtain ⟨j,hj⟩ := od; exact ⟨j+1,by omega⟩
        exact Or.inl ⟨even_iff_two_dvd.mpr (Nat.dvd_gcd (even_iff_two_dvd.mp ed')
          (even_iff_two_dvd.mp even)),od.of_dvd_nat sa⟩
    have bound1 (h : m=1) : 3 ≤ r ∧ 3 ≤ s := by
      have eq : n=r*s := by simpa [h] using order
      constructor
      · by_contra! e
        have le := Nat.mul_le_mul_right s (show r≤2 by omega)
        rw [←eq] at le
        omega
      · by_contra! e
        have le := Nat.mul_le_mul_left r (show s≤2 by omega)
        rw [←eq] at le
        omega
    have bound2 (h : m=2) : 2 ≤ r ∧ 2 ≤ s := by
      constructor
      · by_contra! e
        have u : r=1 := by omega
        simp [u,h] at rsm
        omega
      · by_contra! e
        have u : s=1 := by omega
        simp [u,h] at rsm
        omega
    rcases both with ⟨er,os⟩|⟨or',es⟩
    · apply core_even_first er os hr hs ua ub
      · intro h; have := bound1 h; obtain ⟨i,hi⟩ := er; omega
      · intro h; have := bound2 h; obtain ⟨j,hj⟩ := os; omega
    · obtain ⟨C⟩ := core_even_first es or' hs hr ub ua (fun h => by
        have := bound1 h; obtain ⟨j,hj⟩ := es; omega) (fun h => by
        have := bound2 h; obtain ⟨i,hi⟩ := or'; omega)
      exact ⟨C.swap.pull flip (transpose_first hs _) (transpose_second hr _)⟩
  obtain ⟨C⟩ := core
  obtain ⟨f,v,u⟩ := coordinate_equiv hr hs order.symm da db
  have inv {g : Equiv.Perm (Fin s × Fin r × Fin m)} {w : Equiv.Perm (Fin n)}
      (h : ∀ x, f (g x)=w (f x)) (y) : f.symm (w y)=g (f.symm y) := by
    apply f.injective
    simpa using (h (f.symm y)).symm
  exact extraction pos room (C.pull f.symm (inv v) (inv u))

end TwoHams.Cayley
end

/- EvenDiameter -/
section
open SimpleGraph
namespace TwoHams

variable {n : ℕ} [NeZero n]

def diameterMatching (n : ℕ) [NeZero n] : (completeGraph (Fin n)).Subgraph where
  verts := Set.univ
  Adj x y := (Circulant n {n/2}).Adj x y
  adj_sub := fun h => h.ne
  edge_vert := by simp
  symm := ⟨fun _ _ h => h.symm⟩

theorem diameterMatching_perfect (even : Even n) : (diameterMatching n).IsPerfectMatching := by
  obtain ⟨k,hk⟩ := even
  have hn := NeZero.pos n
  have half : n/2=k := by omega
  let d : Fin n := ⟨k,by omega⟩
  have dd : d+d=0 := by
    apply Fin.ext
    change (k+k)%n=0
    rw [← hk,Nat.mod_self]
  have nz : d ≠ 0 := by intro e; have : k=0 := congrArg Fin.val e; omega
  have adj (x y : Fin n) : (diameterMatching n).Adj x y ↔ y=x+d := by
    change (x≠y ∧ ((x-y).val ∈ ({n/2} : Finset ℕ) ∨ (y-x).val ∈ ({n/2} : Finset ℕ))) ↔ _
    simp only [Finset.mem_singleton,half]
    change (x≠y ∧ ((x-y).val=d.val ∨ (y-x).val=d.val)) ↔ _
    rw [←Fin.ext_iff,←Fin.ext_iff]
    constructor
    · rintro ⟨_,h|h⟩
      · have h' := sub_eq_iff_eq_add.mp h
        rw [h',add_comm d y,add_assoc,dd,add_zero]
      · rw [sub_eq_iff_eq_add.mp h,add_comm]
    · rintro rfl
      exact ⟨by simpa using nz, Or.inr (by abel)⟩
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨x+d,(adj _ _).mpr rfl,fun y h => (adj x y).mp h⟩

end TwoHams
end

/- EvenComplement -/
section
open SimpleGraph
namespace TwoHams

def ExtendsCirculant (n : ℕ) [NeZero n] (w : ℕ) (b : Multiset ℕ) : Prop :=
  ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
    Circulant n (jumps w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
    Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (jumps w)) b

end TwoHams
end

/- EvenTails -/
section
open SimpleGraph
namespace TwoHams

def jump {n : ℕ} [NeZero n] (x y : Fin n) := min (x-y).val (y-x).val

theorem adj_iff_jump {n : ℕ} [NeZero n] {S : Finset ℕ}
    (hs : S ⊆ Finset.Icc 1 (n/2)) (x y : Fin n) :
    (Circulant n S).Adj x y ↔ jump x y ∈ S := by
  change (x≠y ∧ ((x-y).val ∈ S ∨ (y-x).val ∈ S)) ↔ _
  by_cases eq : x=y
  · subst y
    simp only [jump,sub_self,Fin.val_zero,min_self,ne_eq,not_true_eq_false,false_and]
    refine ⟨False.elim,?_⟩
    intro h
    have := (Finset.mem_Icc.mp (hs h)).1
    omega
  have sum : (x-y).val + (y-x).val=n := by
    rcases lt_or_gt_of_ne eq with h|h
    · rw [Fin.coe_sub_iff_lt.mpr h,Fin.coe_sub_iff_le.mpr h.le]
      have : x.val < y.val := h
      have := y.isLt
      omega
    · rw [Fin.coe_sub_iff_le.mpr h.le,Fin.coe_sub_iff_lt.mpr h]
      have : y.val < x.val := h
      have := x.isLt
      omega
  rw [and_iff_right eq]
  unfold jump
  constructor
  · rintro (h|h)
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_left (by omega)]
    · have := (Finset.mem_Icc.mp (hs h)).2
      rwa [min_eq_right (by omega)]
  · intro h
    rcases le_total (x-y).val (y-x).val with le|le
    · exact Or.inl (min_eq_left le ▸ h)
    · exact Or.inr (min_eq_right le ▸ h)

theorem upper_tail {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) (pos : 1 ≤ h) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  obtain ⟨m,hm⟩ := even
  have en : n=2*m := by omega
  clear hm
  subst n
  have half : 2*m/2=m := by omega
  have pair := Cayley.consecutive_hamilton_even (n:=2*m) ⟨m,by omega⟩
  let U := Finset.Icc (w+1) m
  have su : U ⊆ Finset.Icc 1 (2*m/2) := by intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
  rw [half]
  by_cases evenH : Even h
  · obtain ⟨t,ht⟩ := evenH
    let J := diameterMatching (2*m)
    have sj : ({m} : Finset ℕ) ⊆ Finset.Icc 1 (2*m/2) := by simp [half]; omega
    have sr : Finset.Icc (w+1) (w+2*t) ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have adj (x y : Fin (2*m)) : J.Adj x y ↔ jump x y=m := by
      change (Circulant (2*m) {2*m/2}).Adj x y ↔ _
      rw [half,adj_iff_jump sj,Finset.mem_singleton]
    refine ⟨J,diameterMatching_perfect ⟨m,by omega⟩,?_,?_⟩
    · intro x y h
      apply (adj_iff_jump su x y).mpr
      exact Finset.mem_Icc.mpr ⟨by have := (adj x y).mp h; omega,by have := (adj x y).mp h; omega⟩
    · have eq : Circulant (2*m) U \ J.spanningCoe = Circulant (2*m) (Finset.Icc (w+1) (w+2*t)) := by
        ext x y
        change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) ↔ _
        rw [adj_iff_jump su,adj,adj_iff_jump sr]
        simp only [U,Finset.mem_Icc]; omega
      rw [eq,show h=2*t by omega]
      exact even_interval_hams pair _ _ (by omega)
  · let top : Finset ℕ := {m-1,m}
    let A := Finset.Icc (w+1) (w+2*(h/2))
    let J := Prism.matching (m:=m) (by omega)
    have st : top ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; simp only [top,Finset.mem_insert,Finset.mem_singleton] at hx
      apply Finset.mem_Icc.mpr; omega
    have sa : A ⊆ Finset.Icc 1 (2*m/2) := by
      intro x hx; have := Finset.mem_Icc.mp hx; apply Finset.mem_Icc.mpr; omega
    have oddH := Nat.not_even_iff_odd.mp evenH
    obtain ⟨k,hk⟩ := oddH
    have split (d : ℕ) : d∈U ↔ d∈A ∨ d∈top := by
      simp only [U,A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have dis (d : ℕ) : d∈A → d∉top := by
      simp only [A,top,Finset.mem_Icc,Finset.mem_insert,Finset.mem_singleton]; omega
    have incl {x y} (hJ : J.Adj x y) : jump x y∈top :=
      (adj_iff_jump st _ _).mp (Prism.incl (by omega) hJ)
    refine ⟨J,Prism.perfect _,?_,?_⟩
    · intro x y hJ; exact (adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr (incl hJ)))
    · rw [show h=2*(h/2)+1 by omega,rep,Multiset.replicate_add,Multiset.replicate_one]
      apply join (G:=Circulant (2*m) A) (H:=Circulant (2*m) top \ J.spanningCoe) _ _ _
        (even_interval_hams pair _ _ (by omega)) (Prism.hamilton (by omega))
      · intro x y hx
        have ha := (adj_iff_jump sa x y).mp hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inl ha)),fun hJ => dis _ ha (incl hJ)⟩
      · intro x y hx
        exact ⟨(adj_iff_jump su _ _).mpr ((split _).mpr (Or.inr ((adj_iff_jump st _ _).mp hx.1))),hx.2⟩
      · intro e he
        induction e using Sym2.ind with
        | h x y =>
          change ((Circulant (2*m) U).Adj x y ∧ ¬J.Adj x y) at he
          change ((Circulant (2*m) top).Adj x y ∧ ¬J.Adj x y) ↔ ¬(Circulant (2*m) A).Adj x y
          rw [adj_iff_jump st,adj_iff_jump sa]
          have := (split _).mp ((adj_iff_jump su _ _).mp he.1)
          have := dis (jump x y)
          tauto

end TwoHams

namespace TwoHams
open SimpleGraph

end TwoHams
end

/- EvenSquareTail -/
section
open SimpleGraph
namespace TwoHams

private theorem upper_including_zero {n w h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (total : w+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      J.spanningCoe ≤ Circulant n (Finset.Icc (w+1) (n/2)) ∧
      Realizes (Circulant n (Finset.Icc (w+1) (n/2)) \ J.spanningCoe) (rep h n) := by
  rcases Nat.eq_zero_or_pos h with rfl|hpos
  · have eq : Finset.Icc (w+1) (n/2) = {n/2} := by
      ext d; simp only [Finset.mem_Icc,Finset.mem_singleton]; omega
    rw [eq]
    let J := diameterMatching n
    have graph : Circulant n {n/2} = J.spanningCoe := by ext; rfl
    rw [graph]
    exact ⟨J,diameterMatching_perfect even,le_rfl,by
      rw [sdiff_self]; exact ⟨0,by intro e he; simp at he,rfl⟩⟩
  · exact upper_tail even hn total hpos

theorem interval_square_tail_even {n : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (w q h : ℕ) (sum : w+4*q+h=n/2-1) :
    ∃ J : (completeGraph (Fin n)).Subgraph, J.IsPerfectMatching ∧
      Circulant n (Finset.Icc 1 w) ≤ completeGraph (Fin n) \ J.spanningCoe ∧
      Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ Circulant n (Finset.Icc 1 w)) (bulk n 0 q 0 h) := by
  let b := w+4*q
  let A := Circulant n (Finset.Icc 1 w)
  let B := Circulant n (Finset.Icc 1 b)
  let S := Circulant n (Finset.Icc (w+1) b)
  have left : A ≤ B := by
    intro x y hx
    change x≠y ∧ (_ ∈ Finset.Icc 1 b ∨ _ ∈ Finset.Icc 1 b)
    have sub : Finset.Icc 1 w ⊆ Finset.Icc 1 b := Finset.Icc_subset_Icc_right (by dsimp [b]; omega)
    exact ⟨hx.1,hx.2.imp (fun e => sub e) (fun e => sub e)⟩
  have inter : S=B \ A := by
    ext x y
    have form (i j : ℕ) (pos : 0 < i) (bound : j ≤ n/2) :
        (Circulant n (Finset.Icc i j)).Adj x y ↔ min (x-y).val (y-x).val ∈ Finset.Icc i j := by
      exact adj_iff_jump (by intro d hd; have := Finset.mem_Icc.mp hd; apply Finset.mem_Icc.mpr; omega) x y
    change (Circulant n (Finset.Icc (w+1) b)).Adj x y ↔
      ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (Finset.Icc 1 w)).Adj x y)
    rw [form _ _ (by omega) (by dsimp [b]; omega),form _ _ (by decide) (by dsimp [b]; omega),
      form _ _ (by decide) (by omega)]
    simp only [Finset.mem_Icc]; omega
  obtain ⟨J,hJ,jtail,tail⟩ := upper_including_zero even hn (w:=b) (h:=h) sum
  rw [complement_interval b (by dsimp [b]; omega)] at jtail tail
  refine ⟨J,hJ,?_,?_⟩
  · intro x y he
    exact ⟨he.ne,fun hm => (jtail hm).2 (left he)⟩
  · have sq := square_blocks (n:=n) w q (by omega)
    simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero] using
      (show Realizes ((completeGraph (Fin n) \ J.spanningCoe) \ A) (rep (q*n) 4+rep h n) by
        apply join (G:=S) (H:=Bᶜ \ J.spanningCoe) _ _ _ sq tail
        · rw [inter]; intro x y hs
          exact ⟨⟨hs.1.ne,fun hm => (jtail hm).2 hs.1⟩,hs.2⟩
        · intro x y ht
          exact ⟨⟨ht.1.1,ht.2⟩,fun ha => ht.1.2 (left ha)⟩
        · intro e he
          induction e using Sym2.ind with
          | h x y =>
            rw [inter]
            change (x≠y ∧ ¬J.Adj x y) ∧ ¬A.Adj x y at he
            change ((x≠y ∧ ¬B.Adj x y) ∧ ¬J.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
            tauto)

theorem complete_prefix_even {n b w q h : ℕ} [NeZero n] (even : Even n) (hn : 6 ≤ n)
    (sum : b+4*q+h=n/2-1) (room : w+1 ≤ b) {a : Multiset ℕ}
    (base : Realizes (Circulant n (Finset.Icc 1 b \ jumps w)) a) :
    ExtendsCirculant n w (a + bulk n 0 q 0 h) := by
  let A := Circulant n (jumps w)
  let B := Circulant n (Finset.Icc 1 b)
  have sb : Finset.Icc 1 b ⊆ Finset.Icc 1 (n/2) := Finset.Icc_subset_Icc_right (by omega)
  have sub : jumps w ⊆ Finset.Icc 1 b := by
    intro d hd
    unfold jumps at hd
    split at hd <;> simp only [Finset.mem_insert,Finset.mem_Icc] at hd ⊢ <;> omega
  have left : A ≤ B := by
    intro x y he
    exact (adj_iff_jump sb x y).mpr (sub ((adj_iff_jump (sub.trans sb) x y).mp he))
  have eq : Circulant n (Finset.Icc 1 b \ jumps w) = B \ A := by
    ext x y
    change _ ↔ ((Circulant n (Finset.Icc 1 b)).Adj x y ∧ ¬(Circulant n (jumps w)).Adj x y)
    rw [adj_iff_jump (Finset.sdiff_subset.trans sb),adj_iff_jump sb,adj_iff_jump (sub.trans sb)]
    exact Finset.mem_sdiff
  rw [eq] at base
  obtain ⟨J,perfect,incl,tail⟩ := interval_square_tail_even even hn b q h sum
  let G := completeGraph (Fin n) \ J.spanningCoe
  refine ⟨J,perfect,left.trans incl,?_⟩
  apply join (G:=B \ A) (H:=G \ B) _ _ _ base tail
  · intro x y he; exact ⟨incl he.1,he.2⟩
  · intro x y he; exact ⟨he.1,fun ha => he.2 (left ha)⟩
  · intro e he
    induction e using Sym2.ind with
    | h x y =>
      change (G.Adj x y ∧ ¬B.Adj x y) ↔ ¬(B.Adj x y ∧ ¬A.Adj x y)
      change G.Adj x y ∧ ¬A.Adj x y at he
      tauto

end TwoHams
end

/- EvenOddPair -/
section
open SimpleGraph Fin.NatCast
namespace TwoHams

private theorem parity_add_fin {n : ℕ} [NeZero n] (even : Even n) (x y : Fin n) :
    (x+y).val%2=(x.val+y.val)%2 := by
  rw [Fin.val_add,Nat.mod_mod_of_dvd _ even.two_dvd]

private def crosses {n : ℕ} (x y : Fin n) := x.val%2 ≠ y.val%2

private def signedMoves {n : ℕ} [NeZero n] (a b : Fin n) : SimpleGraph (Fin n) where
  Adj x y := crosses x y ∧ ((x.val%2=0 ∧ (y=x+a ∨ y=x+b)) ∨
                              (y.val%2=0 ∧ (x=y+a ∨ x=y+b)))
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem signed_cycle {n : ℕ} [NeZero n] (even : Even n) (hn : 3 ≤ n)
    (c : Fin n) (ec : c.val%2=0) : Realizes (signedMoves (c-1) (c+1)) {n} := by
  let f (x : Fin n) := if x.val%2=0 then x else x+c
  have parity (x) : (f x).val%2=x.val%2 := by
    dsimp [f]; split
    · rfl
    · rw [parity_add_fin even,Nat.add_mod,ec,Nat.add_zero,Nat.mod_mod]
  have inject : Function.Injective f := by
    intro x y e
    have par := congrArg (fun z : Fin n => z.val%2) e
    rw [parity,parity] at par
    by_cases hx : x.val%2=0 <;> simp_all [f]
  have one : Realizes (Circulant n {1}) {n} := single_ham (by omega) (by simp)
  apply relabel _ one
  refine {toEquiv:=Equiv.ofBijective f (Finite.injective_iff_bijective.mp inject),map_rel_iff':=?_}
  have unit (x y : Fin n) : (Circulant n {1}).Adj x y ↔ (y=x+1 ∨ x=y+1) := by
    change (x≠y ∧ ((x-y).val∈({1} : Finset ℕ) ∨ (y-x).val∈({1} : Finset ℕ))) ↔ _
    have val : (1 : Fin n).val=1 := by rw [Fin.val_one',Nat.mod_eq_of_lt (by omega)]
    simp only [Finset.mem_singleton,←val,←Fin.ext_iff,sub_eq_iff_eq_add]
    have nz : (1 : Fin n)≠0 := by intro e; rw [e] at val; simp at val
    grind
  have opp {x y : Fin n} (h : y=x+1 ∨ x=y+1) : crosses x y := by
    have first (v : Fin n) : (v+1).val%2≠v.val%2 := by
      rw [parity_add_fin even,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1<n)]
      omega
    rcases h with rfl|rfl
    · exact (first _).symm
    · exact first _
  intro x y
  rw [unit]
  change (crosses (f x) (f y) ∧ _) ↔ _
  have sym (x y : Fin n) (ex : x.val%2=0) (ey : y.val%2≠0) :
      (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ y=x+1 ∨ x=y+1 := by
    change ((f x).val%2≠(f y).val%2 ∧ (((f x).val%2=0 ∧ _) ∨ ((f y).val%2=0 ∧ _))) ↔ _
    rw [parity x,parity y]
    have ne : x.val%2≠y.val%2 := fun h => ey (h ▸ ex)
    rw [and_iff_right ne]
    simp only [ex,ey,true_and,false_and,or_false]
    simp only [f,if_pos ex,if_neg ey]
    constructor
    · rintro (h|h)
      · right
        calc x = (x+(c-1))-c+1 := by abel
             _ = y+1 := by rw [←h]; abel
      · left
        calc y = (y+c)-c := by abel
             _ = x+1 := by rw [h]; abel
    · rintro (h|h)
      · right; rw [h]; abel
      · left; rw [h]; abel
  by_cases par : crosses x y
  · by_cases hx : x.val%2=0
    · exact sym _ _ hx (by unfold crosses at par; omega)
    · have hy : y.val%2=0 := by unfold crosses at par; omega
      change (signedMoves (c-1) (c+1)).Adj (f x) (f y) ↔ _
      rw [adj_comm,sym _ _ hy hx,or_comm]
  · constructor
    · intro h; exact (par (by simpa only [crosses,parity] using h.1)).elim
    · intro h; exact (par (opp h)).elim

theorem even_distance_two_odd {n d : ℕ} [NeZero n] (even : Even n) (od : Odd d)
    (pos : 0<d) (room : 2*(d+2)<n) :
    Realizes (Circulant n {d,d+2}) (rep 2 n) := by
  let k : Fin n := ((d+1 : ℕ) : Fin n)
  let a : Fin n := (d : Fin n)
  let b : Fin n := ((d+2 : ℕ) : Fin n)
  have kv : k.val=d+1 := Nat.mod_eq_of_lt (by omega)
  have av : a.val=d := Nat.mod_eq_of_lt (by omega)
  have bv : b.val=d+2 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨z,hz⟩ := od
  have negEven : (-k).val%2=0 := by
    have h := parity_add_fin even k (-k)
    simp only [add_neg_cancel,Fin.val_zero,Nat.zero_mod,kv] at h
    omega
  have plus := signed_cycle even (by omega) k (by rw [kv]; omega)
  have minus := signed_cycle even (by omega) (-k) negEven
  have ea : k-1=a := by dsimp [k,a]; push_cast; abel
  have eb : k+1=b := by exact (Nat.cast_succ (d+1)).symm
  rw [ea,eb] at plus
  rw [show -k-1= -b by rw [←eb]; abel,show -k+1= -a by rw [←ea]; abel] at minus
  let G := Circulant n {d,d+2}
  have adj (x y : Fin n) : G.Adj x y ↔ (y=x+a ∨ y=x+b) ∨ (x=y+a ∨ x=y+b) := by
    change (x≠y ∧ ((x-y).val∈({d,d+2} : Finset ℕ) ∨ (y-x).val∈({d,d+2} : Finset ℕ))) ↔ _
    have va (z : Fin n) : z.val=d ↔ z=a := by rw [←av,Fin.ext_iff]
    have vb (z : Fin n) : z.val=d+2 ↔ z=b := by rw [←bv,Fin.ext_iff]
    simp only [Finset.mem_insert,Finset.mem_singleton,va,vb,sub_eq_iff_eq_add,add_comm a,add_comm b]
    have an : a≠0 := by intro e; rw [e] at av; simp at av; omega
    have bn : b≠0 := by intro e; rw [e] at bv; simp at bv
    by_cases e : x=y
    · subst y; simp [an,bn]
    · tauto
  have cross {x y : Fin n} (h : G.Adj x y) : crosses x y := by
    obtain ((h|h)|(h|h)) := (adj x y).mp h <;> unfold crosses <;> rw [h,parity_add_fin even] <;> omega
  have apart {x y : Fin n} (p : y=x+a ∨ y=x+b) (q : x=y+a ∨ x=y+b) : False := by
    have no (s t : Fin n) (hs : s.val=d ∨ s.val=d+2) (ht : t.val=d ∨ t.val=d+2)
        (eq : x=(x+s)+t) : False := by
      have e : s+t=0 := add_left_cancel (a:=x) (by simpa [add_assoc] using eq.symm)
      have tot := congrArg Fin.val e
      simp only [Fin.val_add,Fin.val_zero,Nat.mod_eq_of_lt (show s.val+t.val<n by omega)] at tot
      omega
    rcases p with rfl|rfl <;> rcases q with q|q <;> apply no _ _ (by tauto) (by tauto) q
  have criterion (x y : Fin n) :
      ((signedMoves a b).Adj x y ∨ (signedMoves (-b) (-a)).Adj x y) ↔ G.Adj x y := by
    rw [adj]
    change ((crosses x y ∧ _) ∨ (crosses x y ∧ _)) ↔ _
    simp only [←sub_eq_add_neg,eq_sub_iff_add_eq,eq_comm (a:=x+a),eq_comm (a:=x+b),
      eq_comm (a:=y+a),eq_comm (a:=y+b)]
    constructor
    · tauto
    · intro h
      have c := cross ((adj x y).mpr h)
      have f : x.val%2=0 ∨ y.val%2=0 := by unfold crosses at c; omega
      tauto
  have dis (x y : Fin n) (p : (signedMoves a b).Adj x y) (q : (signedMoves (-b) (-a)).Adj x y) : False := by
    rcases p with ⟨pc,⟨ex,h⟩|⟨ey,h⟩⟩ <;> rcases q with ⟨_,⟨fx,g⟩|⟨fy,g⟩⟩
    all_goals first | exact pc (by omega) | simp only [←sub_eq_add_neg,eq_sub_iff_add_eq] at g
    all_goals apply apart h; rcases g with g|g <;> first | exact Or.inl g.symm | exact Or.inr g.symm
  have both := join (G:=signedMoves a b) (H:=signedMoves (-b) (-a)) (K:=G)
    (fun {x y} h => (criterion x y).mp (Or.inl h)) (fun {x y} h => (criterion x y).mp (Or.inr h))
    (by intro e he; induction e using Sym2.ind with | h x y =>
          exact ⟨fun q p => dis x y p q,((criterion x y).mpr he).resolve_left⟩) plus minus
  exact both

end TwoHams
end

/- Quintuples -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

theorem closed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (x o : Fin 5 → Fin n)
    (step : ∀ i, s(x i,x (i+1)) = stepEdge (o i) (d i)) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  classical
  let S := Finset.univ.image d
  let G := Circulant n S
  have sh : Short n S := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact short i
  have adj (i : Fin 5) : G.Adj (x i) (x (i+1)) :=
    (circulant_edge_iff sh _).mpr ⟨_,Finset.mem_image_of_mem d (Finset.mem_univ i),_,step i⟩
  have one (i : Fin 5) : x i ≠ x (i+1) := (adj i).ne
  have two (i : Fin 5) : x i ≠ x (i+1+1) := by
    intro h
    have he : stepEdge (o i) (d i) = stepEdge (o (i+1)) (d (i+1)) := by
      rw [← step, ← step, ← h, Sym2.eq_swap]
    have bad := di (step_unique (short i) (short (i+1)) he).2
    exact (by decide : ∀ j : Fin 5, j ≠ j+1) i bad
  let p : G.Walk (x 0) (x 0) :=
    .cons (adj 0) (.cons (adj 1) (.cons (adj 2) (.cons (adj 3) (.cons (adj 4) .nil))))
  have hc : p.IsCycle := by
    rw [Walk.isCycle_iff_isPath_tail_and_le_length, Walk.isPath_def]
    have h01 := one 0
    have h12 := one 1
    have h23 := one 2
    have h34 := one 3
    have h40 := one 4
    have h02 := two 0
    have h13 := two 1
    have h24 := two 2
    have h30 := two 3
    have h41 := two 4
    change x 4 ≠ x 0 at h40
    change x 3 ≠ x 0 at h30
    change x 4 ≠ x 1 at h41
    constructor
    · change [x 1,x 2,x 3,x 4,x 0].Nodup
      simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,List.nodup_nil]
      grind
    · exact (by decide : 3 ≤ 5)
  let c : Cycle G := ⟨_,p,hc⟩
  let start := fun k => o (Function.invFun d k)
  apply develop sh c start
  intro e
  change e ∈ [s(x 0,x 1),s(x 1,x 2),s(x 2,x 3),s(x 3,x 4),s(x 4,x 0)] ↔ _
  have src : (∃ i : Fin 5, e = s(x i,x (i+1))) ↔
      ∃ k ∈ S, e = stepEdge (start k) k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨d i,Finset.mem_image_of_mem _ (Finset.mem_univ i),by
        simpa only [start, Function.leftInverse_invFun di i] using hi.trans (step i)⟩
    · rintro ⟨k,hk,he⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact ⟨i,by simpa only [start,Function.leftInverse_invFun di i, step] using he⟩
  rw [← src]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (h|h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
  · rintro ⟨i,h⟩
    fin_cases i <;> tauto

theorem signed_quintuple {n : ℕ} [NeZero n] (d : Fin 5 → ℕ) (di : Function.Injective d)
    (short : ∀ i, 0 < d i ∧ 2*d i < n) (positive : Fin 5 → Bool)
    (v : Fin 5 → Fin n) (signs : ∀ i, v i = if positive i then (d i : Fin n) else -(d i : Fin n))
    (sum : v 0 + v 1 + v 2 + v 3 + v 4 = 0) :
    Realizes (Circulant n (Finset.univ.image d)) (Multiset.replicate n 5) := by
  let x : Fin 5 → Fin n := ![0, v 0, v 0 + v 1, v 0 + v 1 + v 2, v 0 + v 1 + v 2 + v 3]
  have next (i : Fin 5) : x (i+1) = x i + v i := by
    fin_cases i
    · exact (zero_add _).symm
    · rfl
    · rfl
    · rfl
    · exact sum.symm
  let o := fun i => if positive i then x i else x (i+1)
  apply closed_quintuple d di short x o
  intro i
  cases hp : positive i
  · have hv : v i = -(d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]
  · have hv : v i = (d i : Fin n) := by simpa [hp] using signs i
    simp [stepEdge,o,hp,next i,hv]

end TwoHams
end

/- PentagonPlans -/
section
open SimpleGraph Fin.NatCast

namespace TwoHams

structure PentagonRow where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq, Repr

namespace PentagonRow

def labels (P : PentagonRow) := [P.a,P.b,P.c,P.d,P.e]

def balanced (P : PentagonRow) := P.a+P.b+P.c = P.d+P.e

instance (P : PentagonRow) : Decidable P.balanced := inferInstanceAs (Decidable (_ = _))

theorem realizes {n : ℕ} [NeZero n] (P : PentagonRow) (ok : P.balanced)
    (nd : P.labels.Nodup) (sh : Short n P.labels.toFinset) :
    Realizes (Circulant n P.labels.toFinset) (rep n 5) := by
  let d : Fin 5 → ℕ := ![P.a,P.b,P.c,P.d,P.e]
  have mem (i : Fin 5) : d i ∈ P.labels := by fin_cases i <;> simp [d,labels]
  have distinct : Function.Injective d := by
    simp [labels] at nd
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [d]
  let positive : Fin 5 → Bool := ![true,true,true,false,false]
  let v (i : Fin 5) : Fin n := if positive i then ↑(d i) else -↑(d i)
  have bal := congrArg (fun t : ℕ => (t : Fin n)) ok
  change ((P.a+P.b+P.c : ℕ) : Fin n) = ((P.d+P.e : ℕ) : Fin n) at bal
  push_cast at bal
  have sum : v 0+v 1+v 2+v 3+v 4 = 0 := by
    change (P.a : Fin n)+P.b+P.c+-P.d+-P.e = 0
    rw [bal]; abel
  have S : Finset.univ.image d = P.labels.toFinset := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · rintro ⟨i,rfl⟩; exact mem i
    · simp only [labels,List.mem_cons,List.not_mem_nil,or_false]
      rintro (rfl|rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
  exact S ▸ signed_quintuple d distinct (fun i => sh _ (List.mem_toFinset.mpr (mem i)))
    positive v (fun _ => rfl) sum

end PentagonRow

private theorem pentagon_rows {n : ℕ} [NeZero n] (L : List PentagonRow)
    (ok : ∀ P ∈ L, P.balanced) (nd : (L.flatMap PentagonRow.labels).Nodup)
    (sh : Short n (L.flatMap PentagonRow.labels).toFinset) :
    Realizes (Circulant n (L.flatMap PentagonRow.labels).toFinset) (rep (L.length*n) 5) := by
  induction L with
  | nil => simpa [rep] using coprime_hams (n:=n) ∅ (by simp [Short]) (by simp)
  | cons P L ih =>
    simp only [List.flatMap_cons,List.toFinset_append] at sh ⊢
    rw [List.flatMap_cons,List.nodup_append] at nd
    have front := P.realizes (ok _ List.mem_cons_self) nd.1
      (fun d hd => sh _ (Finset.mem_union_left _ hd))
    have rest := ih (fun Q h => ok _ (List.mem_cons_of_mem _ h)) nd.2.1
      (fun d hd => sh _ (Finset.mem_union_right _ hd))
    have disj : Disjoint P.labels.toFinset (L.flatMap PentagonRow.labels).toFinset := by
      rw [Finset.disjoint_left]
      intro d h h'
      exact nd.2.2 _ (List.mem_toFinset.mp h) _ (List.mem_toFinset.mp h') rfl
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,rep,Multiset.replicate_add]
    exact join_jumps sh disj front rest

structure PentagonPlan where
  rows : List PentagonRow
  u : ℕ
  v : ℕ
  deriving Repr

def PentagonPlan.Valid (P : PentagonPlan) (w r : ℕ) : Prop :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).Nodup ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]).toFinset =
    Finset.Icc 1 (w+5*r+2) \ jumps w

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.Valid w r) := by
  unfold PentagonPlan.Valid
  infer_instance

end TwoHams
end

/- LangfordPentagons -/
section
namespace TwoHams

def PentagonBlock (d m : ℕ) : Prop := ∃ L : List PentagonRow,
  L.length = m ∧ (∀ P ∈ L, P.balanced) ∧ (L.flatMap PentagonRow.labels).Nodup ∧
    (L.flatMap PentagonRow.labels).toFinset = Finset.Icc (d+1) (d+5*m)

structure PairBand where
  count : ℕ
  left : ℕ
  right : ℕ

def PairBand.lo (b : PairBand) (i : ℕ) := b.left-i
def PairBand.hi (b : PairBand) (i : ℕ) := b.right+i
def PairBand.diff (b : PairBand) (i : ℕ) := b.hi i-b.lo i

structure LangfordBands (d m : ℕ) (b : Fin 10 → PairBand) : Prop where
  count : ∑ g, (b g).count = m
  range : ∀ g i, i < (b g).count → 1 ≤ (b g).lo i ∧ (b g).lo i < (b g).hi i ∧
    (b g).hi i ≤ 2*m ∧ d ≤ (b g).diff i ∧ (b g).diff i < d+m
  separate : ∀ g g' i j, i < (b g).count → j < (b g').count →
    g ≠ g' ∨ i ≠ j →
    (b g).lo i ≠ (b g').lo j ∧ (b g).hi i ≠ (b g').hi j ∧
    (b g).lo i ≠ (b g').hi j ∧ (b g).hi i ≠ (b g').lo j ∧ (b g).diff i ≠ (b g').diff j

theorem LangfordBands.pentagons {d m : ℕ} {b : Fin 10 → PairBand} (ok : LangfordBands d m b) :
    PentagonBlock d m := by
  classical
  let I := Finset.univ.sigma (fun g : Fin 10 => Finset.range (b g).count)
  let row (i : (_ : Fin 10) × ℕ) : PentagonRow :=
    let z := (b i.1).diff i.2
    let c := d+3*m+1+2*(z-d)
    ⟨z+1,d+m+(b i.1).lo i.2,c,d+m+(b i.1).hi i.2,c+1⟩
  have member (i) : i ∈ I.toList ↔ i.2 < (b i.1).count := by simp [I]
  have fits (i) (hi : i ∈ I.toList) := ok.range i.1 i.2 ((member i).mp hi)
  let L := I.toList.map row
  have len : L.length = m := by simpa [L,I,Finset.card_sigma] using ok.count
  have balanced (P) (hp : P ∈ L) : P.balanced := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have := fits i hi
    dsimp [PentagonRow.balanced,row,PairBand.diff] at *
    omega
  have nd : (L.flatMap PentagonRow.labels).Nodup := by
    unfold L
    rw [List.flatMap_map,List.nodup_flatMap]
    constructor
    · intro i hi
      have := fits i hi
      simp only [PentagonRow.labels,row,List.nodup_cons,List.mem_cons,
        List.not_mem_nil,or_false,List.nodup_nil]
      simp only [not_false_eq_true,and_true]
      omega
    · apply I.nodup_toList.imp_of_mem
      intro i j hi hj ne x xi xj
      have a := fits i hi
      have c := fits j hj
      have sep := ok.separate i.1 j.1 i.2 j.2 ((member _).mp hi) ((member _).mp hj)
        (by by_contra! both; exact ne (Sigma.ext both.1 (heq_of_eq both.2)))
      simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xi xj
      omega
  refine ⟨L,len,balanced,nd,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨P,hP,xP⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hx)
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hP
    have := fits i hi
    simp only [PentagonRow.labels,row,List.mem_cons,List.not_mem_nil,or_false] at xP
    apply Finset.mem_Icc.mpr; omega
  · rw [List.toFinset_card_of_nodup nd]
    have length_labels (A : List PentagonRow) : (A.flatMap PentagonRow.labels).length = 5*A.length := by
      induction A with
      | nil => rfl
      | cons P A ih => simp [PentagonRow.labels] at ih ⊢; omega
    simp only [Nat.card_Icc,length_labels,len]; omega

end TwoHams
end

/- OddLangford -/
section
namespace TwoHams

private def evenDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t+1,2*t+2*u+2⟩,
  ⟨t+1-u,t+u-1,3*t+u+3⟩,
  ⟨u-1,2*u-2,4*t+4⟩,
  ⟨1,2*t+u+1,4*t+u+3⟩,
  ⟨u-1,u-1,4*t+u+4⟩,
  ⟨1,t+u,5*t+u+4⟩,
  ⟨u,2*t+2*u+1,6*t+6⟩,
  ⟨u-1,2*t+u,6*t+u+6⟩,
  ⟨t+1-u,6*t+5,6*t+2*u+5⟩,
  ⟨t+1-u,5*t+u+3,7*t+u+6⟩]

private def oddDefect (t u : ℕ) : Fin 10 → PairBand := ![
  ⟨t+1-u,2*t,2*t+2*u⟩,
  ⟨t+1-u,t+u-2,3*t+u+1⟩,
  ⟨u-1,2*u-3,4*t+2⟩,
  ⟨1,2*t+u,4*t+u+1⟩,
  ⟨u-2,u-2,4*t+u+2⟩,
  ⟨1,t+u-1,5*t+u+1⟩,
  ⟨u-1,2*t+2*u-1,6*t+3⟩,
  ⟨u-1,2*t+u-1,6*t+u+2⟩,
  ⟨t+1-u,6*t+2,6*t+2*u+1⟩,
  ⟨t+1-u,5*t+u,7*t+u+2⟩]

set_option maxHeartbeats 4000000 in
private theorem even_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u) (4*t+3) (evenDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,evenDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [evenDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

set_option maxHeartbeats 4000000 in
private theorem odd_bands {u t : ℕ} (hu : 2 ≤ u) (ht : u ≤ t+1) :
    LangfordBands (2*u-1) (4*t+1) (oddDefect t u) := by
  constructor
  · simp [Fin.sum_univ_succ,oddDefect]; omega
  · intro g i hi
    fin_cases g <;> simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega
  · intro g h i j hi hj ne
    fin_cases g <;> fin_cases h <;>
      simp [oddDefect,PairBand.lo,PairBand.hi,PairBand.diff] at * <;> omega

theorem odd_langford_bands {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : ∃ b, LangfordBands d m b := by
  by_cases even : d%2=0
  · have b := even_bands (u:=d/2) (t:=m/4) (by omega) (by omega)
    refine ⟨evenDefect (m/4) (d/2),?_⟩
    convert b using 1 <;> omega
  · have b := odd_bands (u:=(d+1)/2) (t:=m/4) (by omega) (by omega)
    refine ⟨oddDefect (m/4) ((d+1)/2),?_⟩
    convert b using 1 <;> omega

theorem odd_langford_pentagons {d m : ℕ} (hd : 4 ≤ d) (room : 2*d-1 ≤ m)
    (cong : m%4 = (2*d-1)%4) : PentagonBlock d m := by
  obtain ⟨b,ok⟩ := odd_langford_bands hd room cong
  exact ok.pentagons

end TwoHams
end

/- JumpPartition -/
section
namespace TwoHams

def availableLabels (w b : ℕ) := (List.range' 1 b).filter (fun i => i ∉ jumps w)

def labelMask : List ℕ → ℕ
  | [] => 0
  | i :: xs => 2^i ||| labelMask xs

theorem mask_mem (xs : List ℕ) (i : ℕ) : (labelMask xs).testBit i = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [labelMask]
  | cons a xs ih =>
    simp only [labelMask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,List.mem_cons]
    tauto

def sameLabels (xs ys : List ℕ) := labelMask xs = labelMask ys ∧ xs.length = ys.length

instance (xs ys : List ℕ) : Decidable (sameLabels xs ys) := by unfold sameLabels; infer_instance

theorem verified_labels {xs : List ℕ} {w b : ℕ}
    (test : sameLabels xs (availableLabels w b)) :
    xs.Nodup ∧ xs.toFinset = Finset.Icc 1 b \ jumps w := by
  let ys := availableLabels w b
  have nd : ys.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have eq : xs.toFinset = ys.toFinset := by
    ext i
    simp only [List.mem_toFinset,← mask_mem,test.1,ys]
  constructor
  · have card : xs.toFinset.card = xs.length := by rw [eq,List.toFinset_card_of_nodup nd,test.2]
    exact Multiset.toFinset_card_eq_card_iff_nodup.mp (show (xs : Multiset ℕ).toFinset.card = _ from card)
  · rw [eq]
    ext i
    simp only [ys,availableLabels,List.mem_toFinset,List.mem_filter,List.mem_range'_1,
      decide_eq_true_eq,Finset.mem_sdiff,Finset.mem_Icc]
    rw [show i < 1+b ↔ i ≤ b by omega]

end TwoHams
end

/- PentagonSchedule -/
section
namespace TwoHams

def PentagonPlan.check (P : PentagonPlan) (w r : ℕ) :=
  P.rows.length = r ∧ (∀ x ∈ P.rows, x.balanced) ∧
  (P.u+1 = P.v ∨ P.u+2 = P.v) ∧
  sameLabels ((P.rows.flatMap PentagonRow.labels) ++ [P.u,P.v]) (availableLabels w (w+5*r+2))

instance (P : PentagonPlan) (w r : ℕ) : Decidable (P.check w r) := by
  unfold PentagonPlan.check; infer_instance

theorem PentagonPlan.valid_of_check {P : PentagonPlan} {w r : ℕ} (h : P.check w r) : P.Valid w r := by
  obtain ⟨l,v,d,s⟩ := h
  obtain ⟨nd,eq⟩ := verified_labels s
  exact ⟨l,v,nd,d,eq⟩

namespace PentagonTable

def limit : ℕ → ℕ
  | 4 => 6 | 5 => 30 | 6 => 32 | 7 => 12 | 8 => 14 | _ => 0

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else s

def grows (w r : ℕ) : Prop :=
  let s := seed w r
  s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s

instance (w r : ℕ) : Decidable (grows w r) := by unfold grows; infer_instance

end PentagonTable
end TwoHams
end

/- EvenPentagonPlans -/
section
open SimpleGraph
namespace TwoHams

def PentagonPlan.EvenPair (P : PentagonPlan) := P.u+1=P.v ∨ Odd P.u

instance (P : PentagonPlan) : Decidable P.EvenPair := by unfold PentagonPlan.EvenPair; infer_instance

theorem PentagonPlan.realizes_even {n w r h : ℕ} [NeZero n] (even : Even n)
    (hn : 16 ≤ n) (P : PentagonPlan) (ok : P.Valid w r) (pair : P.EvenPair)
    (hh : 2 ≤ h) (total : w+5*r+h=n/2-1) :
    ExtendsCirculant n w (bulk n 0 0 r h) := by
  obtain ⟨len,balanced,nd,uv,cover⟩ := ok
  let Q := (P.rows.flatMap PentagonRow.labels).toFinset
  let D : Finset ℕ := {P.u,P.v}
  let B := w+5*r+2
  let A := Finset.Icc 1 B \ jumps w
  have union : Q ∪ D = A := by simpa [Q,D,A,B] using cover
  have sh : Short n (Q ∪ D) := by
    rw [union]; intro d hd
    have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hd).1
    dsimp [B] at this; omega
  have base := pentagon_rows P.rows balanced (List.nodup_append'.mp nd).1
    (fun d hd => sh _ (Finset.mem_union_left D hd))
  have su := sh P.u (Finset.mem_union_right Q (show P.u ∈ D by simp [D]))
  have sv := sh P.v (Finset.mem_union_right Q (show P.v ∈ D by simp [D]))
  have ham : Realizes (Circulant n D) (rep 2 n) := by
    rcases uv with eq|eq
    · simpa [D,←eq] using Cayley.consecutive_hamilton_even even P.u su.1 (by omega)
    · have od : Odd P.u := (show P.u+1=P.v ∨ Odd P.u from pair).resolve_left (by omega)
      simpa [D,←eq] using even_distance_two_odd even od su.1 (by omega)
  have dis : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro d hd hd'
    apply (List.nodup_append'.mp nd).2.2 (List.mem_toFinset.mp hd)
    simpa [D] using hd'
  have front := join_jumps sh dis base ham
  rw [union,len] at front
  have all := complete_prefix_even (q:=0) (h:=h-2) even (by omega) (by dsimp [B]; omega)
    (by dsimp [B]; omega) front
  simpa only [bulk,parts,rep,Nat.zero_mul,Multiset.replicate_zero,zero_add,add_zero,
    add_assoc,←Multiset.replicate_add,show 2+(h-2)=h by omega] using all

def EvenPentagonPlan (w r : ℕ) := ∃ P : PentagonPlan, P.Valid w r ∧ P.EvenPair

theorem EvenPentagonPlan.extend {w s m : ℕ} (base : EvenPentagonPlan w s)
    (block : PentagonBlock (w+5*s+2) m) : EvenPentagonPlan w (s+m) := by
  obtain ⟨P,ok,even⟩ := base
  obtain ⟨L,ll,balanced,fresh,cover⟩ := block
  let Q : PentagonPlan := ⟨P.rows++L,P.u,P.v⟩
  refine ⟨Q,?_,even⟩
  obtain ⟨len,oldBalanced,nd,uv,cov⟩ := ok
  change (PentagonPlan.mk (P.rows++L) P.u P.v).Valid w (s+m)
  refine ⟨?_,?_,?_,uv,?_⟩
  · simp [len,ll]
  · intro x hx
    exact (List.mem_append.mp hx).elim (oldBalanced x) (balanced x)
  · let A := P.rows.flatMap PentagonRow.labels
    let B := L.flatMap PentagonRow.labels
    let C := [P.u,P.v]
    have oldB (x : ℕ) (h : x ∈ A++C) : x ≤ w+5*s+2 := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ ((P.rows.flatMap PentagonRow.labels)++[P.u,P.v]).toFinset at hx
      rw [cov] at hx
      exact (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hx).1).2
    have newB (x : ℕ) (h : x ∈ B) : w+5*s+2 < x := by
      have hx := List.mem_toFinset.mpr h
      change x ∈ (L.flatMap PentagonRow.labels).toFinset at hx
      rw [cover] at hx
      exact (Finset.mem_Icc.mp hx).1
    rw [List.flatMap_append,List.nodup_append']
    have disj : List.Disjoint (A++C) B := fun x h h' => by have := oldB x h; have := newB x h'; omega
    have o := List.nodup_append'.mp nd
    exact ⟨List.nodup_append'.mpr ⟨o.1,fresh,fun x h => disj (List.mem_append_left _ h)⟩,
      o.2.1,fun x h hc => (List.mem_append.mp h).elim (fun ha => o.2.2 ha hc)
        (disj (List.mem_append_right _ hc))⟩
  · rw [List.flatMap_append,List.toFinset_append,List.toFinset_append,Finset.union_right_comm,
      ← List.toFinset_append,cov,cover]
    ext x
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_Icc]
    have small : x ∈ jumps w → x ≤ w+1 := by
      intro h
      unfold jumps at h
      split at h <;> simp only [Finset.mem_insert,Finset.mem_Icc] at h <;> omega
    by_cases h : x ∈ jumps w
    · have := small h
      simp [h]; omega
    · simp [h]; omega

end TwoHams
end

/- EvenPentagonCertificates -/
section
namespace TwoHams.EvenPentagons

def seed (w r : ℕ) : ℕ :=
  let s := (2*w+3-r%4)%4
  if w=8 ∧ s=1 then 5 else if w=6 ∧ s=0 then 4 else s

def bounded (w r : ℕ) := r ≤ PentagonTable.limit w ∨ r < seed w r ∨
  r-seed w r < 2*(w+5*seed w r+2)-1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_0 : EvenPentagonPlan 8 0 :=
  ⟨⟨[],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_2 : EvenPentagonPlan 8 2 :=
  ⟨⟨[⟨12,17,9,20,18⟩, ⟨10,14,11,19,16⟩],13,15⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_3 : EvenPentagonPlan 8 3 :=
  ⟨⟨[⟨19,14,13,24,22⟩, ⟨12,15,16,23,20⟩, ⟨11,18,17,21,25⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_4 : EvenPentagonPlan 8 4 :=
  ⟨⟨[⟨12,20,22,29,25⟩, ⟨23,15,13,24,27⟩, ⟨11,14,21,16,30⟩, ⟨18,17,19,28,26⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_5 : EvenPentagonPlan 8 5 :=
  ⟨⟨[⟨26,10,21,24,33⟩, ⟨27,17,14,30,28⟩, ⟨18,31,20,34,35⟩, ⟨12,25,15,29,23⟩, ⟨13,22,16,32,19⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_6 : EvenPentagonPlan 8 6 :=
  ⟨⟨[⟨12,24,21,31,26⟩, ⟨29,19,14,35,27⟩, ⟨23,25,22,36,34⟩, ⟨15,39,13,37,30⟩, ⟨33,20,17,38,32⟩, ⟨28,10,18,40,16⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_7 : EvenPentagonPlan 8 7 :=
  ⟨⟨[⟨23,12,27,38,24⟩, ⟨30,15,11,43,13⟩, ⟨17,16,26,31,28⟩, ⟨36,29,14,42,37⟩, ⟨25,33,19,45,32⟩, ⟨22,35,21,34,44⟩, ⟨41,20,18,40,39⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_8 : EvenPentagonPlan 8 8 :=
  ⟨⟨[⟨43,26,13,46,36⟩, ⟨37,11,17,20,45⟩, ⟨19,23,24,16,50⟩, ⟨44,12,33,48,41⟩, ⟨29,15,21,30,35⟩, ⟨28,25,18,32,39⟩, ⟨31,14,38,49,34⟩, ⟨27,22,40,47,42⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_9 : EvenPentagonPlan 8 9 :=
  ⟨⟨[⟨17,22,35,47,27⟩, ⟨15,14,54,39,44⟩, ⟨50,33,10,45,48⟩, ⟨55,21,29,52,53⟩, ⟨43,24,13,49,31⟩, ⟨26,12,19,16,41⟩, ⟨23,20,32,37,38⟩, ⟨18,30,40,46,42⟩, ⟨28,25,34,36,51⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_10 : EvenPentagonPlan 8 10 :=
  ⟨⟨[⟨36,34,20,40,50⟩, ⟨45,18,22,29,56⟩, ⟨17,33,58,59,49⟩, ⟨19,26,47,41,51⟩, ⟨16,31,12,15,44⟩, ⟨14,30,25,42,27⟩, ⟨13,53,21,35,52⟩, ⟨48,23,38,54,55⟩, ⟨46,10,32,60,28⟩, ⟨39,24,37,43,57⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_11 : EvenPentagonPlan 8 11 :=
  ⟨⟨[⟨14,58,13,40,45⟩, ⟨23,33,16,17,55⟩, ⟨28,42,46,65,51⟩, ⟨19,27,38,64,20⟩, ⟨22,37,36,39,56⟩, ⟨52,30,26,59,49⟩, ⟨61,31,15,47,60⟩, ⟨25,24,18,35,32⟩, ⟨44,11,41,53,43⟩, ⟨62,21,34,63,54⟩, ⟨12,57,29,48,50⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_12 : EvenPentagonPlan 8 12 :=
  ⟨⟨[⟨28,67,39,64,70⟩, ⟨12,42,53,41,66⟩, ⟨34,38,52,63,61⟩, ⟨22,35,27,33,51⟩, ⟨19,45,54,69,49⟩, ⟨25,26,32,15,68⟩, ⟨43,14,20,59,18⟩, ⟨37,60,16,48,65⟩, ⟨29,46,36,55,56⟩, ⟨30,17,23,57,13⟩, ⟨44,31,11,62,24⟩, ⟨40,21,47,50,58⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_13 : EvenPentagonPlan 8 13 :=
  ⟨⟨[⟨10,32,47,23,66⟩, ⟨22,41,12,35,40⟩, ⟨24,52,54,73,57⟩, ⟨15,71,19,49,56⟩, ⟨51,61,20,68,64⟩, ⟨65,14,17,62,34⟩, ⟨37,33,42,74,38⟩, ⟨72,31,16,59,60⟩, ⟨67,43,13,75,48⟩, ⟨58,27,30,46,69⟩, ⟨36,18,29,28,55⟩, ⟨25,44,26,45,50⟩, ⟨63,21,39,53,70⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_14 : EvenPentagonPlan 8 14 :=
  ⟨⟨[⟨80,12,56,79,69⟩, ⟨59,30,29,71,47⟩, ⟨37,17,58,73,39⟩, ⟨15,49,63,53,74⟩, ⟨52,36,22,77,33⟩, ⟨19,57,20,18,78⟩, ⟨46,38,31,65,50⟩, ⟨21,62,16,45,54⟩, ⟨10,42,72,64,60⟩, ⟨14,55,32,35,66⟩, ⟨26,67,23,41,75⟩, ⟨51,13,48,68,44⟩, ⟨24,25,70,76,43⟩, ⟨27,40,28,34,61⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_15 : EvenPentagonPlan 8 15 :=
  ⟨⟨[⟨17,32,77,67,59⟩, ⟨66,26,27,56,63⟩, ⟨22,30,20,35,37⟩, ⟨60,23,57,75,65⟩, ⟨54,11,81,78,68⟩, ⟨46,38,29,74,39⟩, ⟨15,42,70,83,44⟩, ⟨36,21,76,48,85⟩, ⟨28,45,50,43,80⟩, ⟨33,25,58,34,82⟩, ⟨55,12,16,64,19⟩, ⟨79,41,13,61,72⟩, ⟨24,49,62,84,51⟩, ⟨71,18,53,73,69⟩, ⟨31,14,47,40,52⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_16 : EvenPentagonPlan 8 16 :=
  ⟨⟨[⟨54,35,16,53,52⟩, ⟨20,33,85,63,75⟩, ⟨43,66,41,88,62⟩, ⟨12,89,67,82,86⟩, ⟨26,37,27,19,71⟩, ⟨84,30,25,78,61⟩, ⟨24,58,15,38,59⟩, ⟨44,49,34,72,55⟩, ⟨46,48,73,87,80⟩, ⟨13,18,74,28,77⟩, ⟨50,22,64,60,76⟩, ⟨17,90,31,57,81⟩, ⟨29,83,32,65,79⟩, ⟨21,45,23,47,42⟩, ⟨70,36,14,69,51⟩, ⟨11,40,56,68,39⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_17 : EvenPentagonPlan 8 17 :=
  ⟨⟨[⟨29,58,19,88,18⟩, ⟨46,56,53,62,93⟩, ⟨28,30,63,32,89⟩, ⟨25,59,24,70,38⟩, ⟨73,52,33,82,76⟩, ⟨35,21,51,41,66⟩, ⟨57,67,49,90,83⟩, ⟨69,65,48,87,95⟩, ⟨27,81,20,50,78⟩, ⟨43,10,31,68,16⟩, ⟨79,13,37,85,44⟩, ⟨54,15,42,36,75⟩, ⟨92,39,14,61,84⟩, ⟨26,34,91,71,80⟩, ⟨74,40,22,64,72⟩, ⟨47,17,77,55,86⟩, ⟨60,45,12,23,94⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_18 : EvenPentagonPlan 8 18 :=
  ⟨⟨[⟨61,14,50,53,72⟩, ⟨45,15,41,20,81⟩, ⟨75,17,47,74,65⟩, ⟨58,40,24,46,76⟩, ⟨64,84,31,87,92⟩, ⟨95,22,12,85,44⟩, ⟨13,35,77,32,93⟩, ⟨48,57,18,97,26⟩, ⟨60,29,88,78,99⟩, ⟨34,37,33,68,36⟩, ⟨66,19,21,27,79⟩, ⟨70,10,25,16,89⟩, ⟨49,23,56,55,73⟩, ⟨69,38,82,91,98⟩, ⟨39,59,96,94,100⟩, ⟨30,80,43,86,67⟩, ⟨51,52,42,62,83⟩, ⟨54,71,28,90,63⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_20 : EvenPentagonPlan 8 20 :=
  ⟨⟨[⟨23,88,94,101,104⟩, ⟨72,92,43,110,97⟩, ⟨27,38,42,61,46⟩, ⟨62,12,31,25,80⟩, ⟨95,39,45,96,83⟩, ⟨85,86,14,107,78⟩, ⟨50,51,18,99,20⟩, ⟨22,70,34,109,17⟩, ⟨15,68,76,100,59⟩, ⟨60,48,57,102,63⟩, ⟨37,36,75,71,77⟩, ⟨24,84,13,93,28⟩, ⟨103,32,44,98,81⟩, ⟨90,64,40,105,89⟩, ⟨21,47,30,29,69⟩, ⟨53,54,16,41,82⟩, ⟨79,19,33,65,66⟩, ⟨26,58,56,49,91⟩, ⟨35,108,11,87,67⟩, ⟨73,52,55,106,74⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_21 : EvenPentagonPlan 8 21 :=
  ⟨⟨[⟨31,90,62,83,100⟩, ⟨75,43,14,67,65⟩, ⟨13,112,55,108,72⟩, ⟨49,15,32,26,70⟩, ⟨57,64,87,110,98⟩, ⟨34,79,29,37,105⟩, ⟨47,54,86,103,84⟩, ⟨66,104,45,109,106⟩, ⟨36,44,28,52,56⟩, ⟨115,30,39,111,73⟩, ⟨48,42,94,85,99⟩, ⟨19,58,68,71,74⟩, ⟨38,17,82,61,76⟩, ⟨27,22,92,101,40⟩, ⟨53,59,18,95,35⟩, ⟨24,77,46,97,50⟩, ⟨91,20,12,21,102⟩, ⟨80,25,16,88,33⟩, ⟨23,114,10,69,78⟩, ⟨51,63,89,107,96⟩, ⟨41,60,93,113,81⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_22 : EvenPentagonPlan 8 22 :=
  ⟨⟨[⟨36,101,15,112,40⟩, ⟨118,30,34,77,105⟩, ⟨52,16,115,107,76⟩, ⟨50,69,56,66,109⟩, ⟨47,95,67,110,99⟩, ⟨54,46,38,58,80⟩, ⟨53,23,28,31,73⟩, ⟨12,29,64,27,78⟩, ⟨62,85,18,71,94⟩, ⟨59,90,83,119,113⟩, ⟨37,25,93,87,68⟩, ⟨61,26,44,39,92⟩, ⟨91,13,10,17,97⟩, ⟨63,104,51,98,120⟩, ⟨33,48,74,106,49⟩, ⟨55,42,117,114,100⟩, ⟨24,88,65,75,102⟩, ⟨111,19,35,81,84⟩, ⟨14,116,21,108,43⟩, ⟨22,82,32,57,79⟩, ⟨20,60,86,96,70⟩, ⟨89,45,41,72,103⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_24 : EvenPentagonPlan 8 24 :=
  ⟨⟨[⟨72,42,80,73,121⟩, ⟨70,127,20,105,112⟩, ⟨107,64,53,124,100⟩, ⟨15,104,41,47,113⟩, ⟨61,31,48,26,114⟩, ⟨11,89,125,128,97⟩, ⟨51,82,19,57,95⟩, ⟨55,18,116,96,93⟩, ⟨16,33,76,79,46⟩, ⟨12,17,130,91,68⟩, ⟨101,21,40,103,59⟩, ⟨75,27,32,74,60⟩, ⟨63,50,43,126,30⟩, ⟨34,108,13,49,106⟩, ⟨84,39,22,87,58⟩, ⟨24,120,25,71,98⟩, ⟨29,37,123,90,99⟩, ⟨117,56,23,78,118⟩, ⟨65,14,92,94,77⟩, ⟨45,81,67,83,110⟩, ⟨35,102,44,115,66⟩, ⟨85,119,36,129,111⟩, ⟨52,38,86,122,54⟩, ⟨62,28,88,109,69⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_25 : EvenPentagonPlan 8 25 :=
  ⟨⟨[⟨31,16,25,29,43⟩, ⟨35,51,53,83,56⟩, ⟨32,60,45,104,33⟩, ⟨46,75,69,92,98⟩, ⟨54,50,80,63,121⟩, ⟨49,66,26,52,89⟩, ⟨36,86,123,135,110⟩, ⟨111,71,64,120,126⟩, ⟨82,113,65,127,133⟩, ⟨10,20,109,105,34⟩, ⟨39,62,79,55,125⟩, ⟨59,88,30,93,84⟩, ⟨70,40,17,27,100⟩, ⟨14,22,91,12,115⟩, ⟨90,37,19,61,85⟩, ⟨77,96,73,112,134⟩, ⟨74,23,107,117,87⟩, ⟨21,118,47,67,119⟩, ⟨28,42,106,48,128⟩, ⟨44,15,76,57,78⟩, ⟨97,95,41,101,132⟩, ⟨122,24,108,130,124⟩, ⟨13,68,94,103,72⟩, ⟨38,58,114,129,81⟩, ⟨99,116,18,102,131⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_26 : EvenPentagonPlan 8 26 :=
  ⟨⟨[⟨15,67,51,26,107⟩, ⟨129,12,137,138,140⟩, ⟨108,93,63,125,139⟩, ⟨14,102,134,123,127⟩, ⟨135,33,46,109,105⟩, ⟨36,84,53,83,90⟩, ⟨122,59,40,118,103⟩, ⟨28,113,60,101,100⟩, ⟨79,20,55,132,22⟩, ⟨106,21,66,62,131⟩, ⟨119,64,23,136,70⟩, ⟨44,98,114,130,126⟩, ⟨121,30,89,116,124⟩, ⟨41,69,42,57,95⟩, ⟨16,96,54,74,92⟩, ⟨76,87,29,104,88⟩, ⟨10,58,85,97,56⟩, ⟨34,111,27,99,73⟩, ⟨49,82,94,110,115⟩, ⟨43,38,32,48,65⟩, ⟨77,81,45,117,86⟩, ⟨35,91,31,120,37⟩, ⟨128,61,24,133,80⟩, ⟨75,25,17,39,78⟩, ⟨68,18,13,52,47⟩, ⟨71,19,72,50,112⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_28 : EvenPentagonPlan 8 28 :=
  ⟨⟨[⟨53,36,20,75,34⟩, ⟨56,106,32,107,87⟩, ⟨113,58,22,111,82⟩, ⟨41,49,35,46,79⟩, ⟨23,135,70,142,86⟩, ⟨123,102,40,140,125⟩, ⟨28,121,12,57,104⟩, ⟨133,13,69,88,127⟩, ⟨17,26,150,130,63⟩, ⟨16,73,124,114,99⟩, ⟨11,27,116,90,64⟩, ⟨51,93,54,72,126⟩, ⟨14,108,62,139,45⟩, ⟨94,47,101,122,120⟩, ⟨48,42,78,68,100⟩, ⟨92,105,50,119,128⟩, ⟨15,147,24,131,55⟩, ⟨38,25,18,29,52⟩, ⟨84,95,81,117,143⟩, ⟨67,132,66,129,136⟩, ⟨19,112,61,44,148⟩, ⟨65,118,43,146,80⟩, ⟨98,60,59,134,83⟩, ⟨103,37,138,137,141⟩, ⟨21,85,39,74,71⟩, ⟨77,96,33,109,97⟩, ⟨115,31,89,91,144⟩, ⟨76,149,30,145,110⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_29 : EvenPentagonPlan 8 29 :=
  ⟨⟨[⟨24,126,12,22,140⟩, ⟨14,27,155,55,141⟩, ⟨151,36,15,66,136⟩, ⟨47,26,62,97,38⟩, ⟨29,40,77,128,18⟩, ⟨63,61,81,109,96⟩, ⟨107,58,85,121,129⟩, ⟨89,154,31,131,143⟩, ⟨41,124,42,116,91⟩, ⟨34,30,127,118,73⟩, ⟨33,125,76,135,99⟩, ⟨54,93,98,122,123⟩, ⟨23,19,152,60,134⟩, ⟨80,65,17,56,106⟩, ⟨46,113,52,144,67⟩, ⟨35,45,59,102,37⟩, ⟨74,49,78,69,132⟩, ⟨120,53,21,115,79⟩, ⟨105,114,84,150,153⟩, ⟨87,43,82,95,117⟩, ⟨51,142,20,130,83⟩, ⟨101,71,28,92,108⟩, ⟨57,44,112,75,138⟩, ⟨68,39,10,13,104⟩, ⟨88,133,72,145,148⟩, ⟨48,70,139,111,146⟩, ⟨100,25,64,103,86⟩, ⟨16,147,50,94,119⟩, ⟨32,90,137,110,149⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_30 : EvenPentagonPlan 8 30 :=
  ⟨⟨[⟨36,20,112,100,68⟩, ⟨45,16,126,153,34⟩, ⟨115,17,111,92,151⟩, ⟨87,27,70,142,42⟩, ⟨32,29,66,63,64⟩, ⟨128,116,13,107,150⟩, ⟨114,53,80,158,89⟩, ⟨99,55,73,125,102⟩, ⟨54,62,65,50,131⟩, ⟨157,56,14,72,155⟩, ⟨71,139,22,86,146⟩, ⟨52,118,60,156,74⟩, ⟨15,69,40,98,26⟩, ⟨24,109,137,132,138⟩, ⟨91,67,95,104,149⟩, ⟨57,58,136,134,117⟩, ⟨88,35,10,85,48⟩, ⟨120,135,21,133,143⟩, ⟨39,101,130,148,122⟩, ⟨28,59,44,25,106⟩, ⟨33,110,79,103,119⟩, ⟨12,46,38,18,78⟩, ⟨30,41,96,144,23⟩, ⟨77,76,141,154,140⟩, ⟨108,31,51,43,147⟩, ⟨19,75,159,129,124⟩, ⟨47,83,127,152,105⟩, ⟨37,90,49,82,94⟩, ⟨123,61,97,160,121⟩, ⟨93,81,84,145,113⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_32 : EvenPentagonPlan 8 32 :=
  ⟨⟨[⟨15,128,78,108,113⟩, ⟨71,11,94,74,102⟩, ⟨54,157,81,155,137⟩, ⟨20,76,159,168,87⟩, ⟨65,53,111,107,122⟩, ⟨98,99,51,114,134⟩, ⟨166,82,58,142,164⟩, ⟨85,33,165,152,131⟩, ⟨18,42,115,32,143⟩, ⟨88,60,129,123,154⟩, ⟨75,34,44,23,130⟩, ⟨22,162,17,109,92⟩, ⟨48,91,70,40,169⟩, ⟨83,45,59,126,61⟩, ⟨30,29,90,124,25⟩, ⟨72,21,116,125,84⟩, ⟨14,77,66,47,110⟩, ⟨67,139,100,170,136⟩, ⟨133,37,39,140,69⟩, ⟨80,150,68,147,151⟩, ⟨121,28,38,146,41⟩, ⟨64,101,24,36,153⟩, ⟨103,120,104,167,160⟩, ⟨19,118,97,141,93⟩, ⟨46,12,117,63,112⟩, ⟨105,135,31,144,127⟩, ⟨57,163,50,132,138⟩, ⟨89,96,62,161,86⟩, ⟨52,95,27,55,119⟩, ⟨26,145,56,79,148⟩, ⟨73,13,106,43,149⟩, ⟨35,16,156,49,158⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_33 : EvenPentagonPlan 8 33 :=
  ⟨⟨[⟨38,74,47,73,86⟩, ⟨96,134,95,171,154⟩, ⟨19,82,69,10,160⟩, ⟨130,37,115,116,166⟩, ⟨85,48,172,132,173⟩, ⟨103,39,144,161,125⟩, ⟨80,76,90,106,140⟩, ⟨72,43,17,23,109⟩, ⟨81,51,175,159,148⟩, ⟨122,55,12,168,21⟩, ⟨133,67,83,118,165⟩, ⟨46,89,70,104,101⟩, ⟨147,16,41,35,169⟩, ⟨22,52,149,163,60⟩, ⟨71,68,30,18,151⟩, ⟨36,139,57,58,174⟩, ⟨120,59,121,155,145⟩, ⟨87,56,25,15,153⟩, ⟨127,112,33,164,108⟩, ⟨93,113,97,162,141⟩, ⟨40,156,29,102,123⟩, ⟨77,45,110,94,138⟩, ⟨28,143,63,88,146⟩, ⟨62,66,137,136,129⟩, ⟨24,49,64,105,32⟩, ⟨44,107,157,158,150⟩, ⟨61,26,50,20,117⟩, ⟨128,14,13,31,124⟩, ⟨78,99,119,126,170⟩, ⟨54,53,152,92,167⟩, ⟨100,79,27,75,131⟩, ⟨65,98,42,91,114⟩, ⟨34,84,135,142,111⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_34 : EvenPentagonPlan 8 34 :=
  ⟨⟨[⟨85,159,34,166,112⟩, ⟨161,56,81,167,131⟩, ⟨89,111,75,101,174⟩, ⟨124,12,16,25,127⟩, ⟨35,73,141,172,77⟩, ⟨30,15,169,178,36⟩, ⟨37,91,116,94,150⟩, ⟨117,48,146,147,164⟩, ⟨22,79,157,126,132⟩, ⟨142,23,58,176,47⟩, ⟨52,168,49,173,96⟩, ⟨21,138,41,40,160⟩, ⟨76,65,24,122,43⟩, ⟨44,139,149,170,162⟩, ⟨13,113,109,105,130⟩, ⟨70,46,158,155,119⟩, ⟨72,20,80,145,27⟩, ⟨137,67,95,143,156⟩, ⟨97,32,144,98,175⟩, ⟨17,92,61,68,102⟩, ⟨28,45,100,69,104⟩, ⟨38,74,120,114,118⟩, ⟨78,86,64,125,103⟩, ⟨54,171,51,140,136⟩, ⟨63,106,29,115,83⟩, ⟨26,107,50,121,62⟩, ⟨93,10,129,133,99⟩, ⟨33,18,66,60,57⟩, ⟨177,42,39,135,123⟩, ⟨53,148,88,110,179⟩, ⟨163,151,19,153,180⟩, ⟨90,165,31,152,134⟩, ⟨59,108,71,84,154⟩, ⟨82,14,87,55,128⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_36 : EvenPentagonPlan 8 36 :=
  ⟨⟨[⟨12,175,49,72,164⟩, ⟨139,23,132,172,122⟩, ⟨148,63,104,130,185⟩, ⟨84,19,133,87,149⟩, ⟨71,14,129,112,102⟩, ⟨38,75,33,94,52⟩, ⟨91,31,39,68,93⟩, ⟨126,179,37,189,153⟩, ⟨118,11,35,97,67⟩, ⟨74,36,51,119,42⟩, ⟨165,13,105,127,156⟩, ⟨141,43,137,178,143⟩, ⟨28,150,173,183,168⟩, ⟨58,124,90,158,114⟩, ⟨17,157,18,83,109⟩, ⟨106,136,101,176,167⟩, ⟨64,169,78,121,190⟩, ⟨66,20,50,16,120⟩, ⟨155,163,47,181,184⟩, ⟨69,131,34,161,73⟩, ⟨62,99,41,125,77⟩, ⟨113,24,123,180,80⟩, ⟨170,29,27,134,92⟩, ⟨61,111,55,162,65⟩, ⟨57,145,144,187,159⟩, ⟨142,117,46,128,177⟩, ⟨88,81,54,108,115⟩, ⟨56,146,44,186,60⟩, ⟨25,40,96,79,82⟩, ⟨86,107,116,174,135⟩, ⟨45,151,110,140,166⟩, ⟨147,21,95,160,103⟩, ⟨154,171,15,188,152⟩, ⟨26,48,85,59,100⟩, ⟨76,30,98,22,182⟩, ⟨89,70,32,138,53⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_37 : EvenPentagonPlan 8 37 :=
  ⟨⟨[⟨33,156,140,165,164⟩, ⟨132,182,49,176,187⟩, ⟨65,16,171,154,98⟩, ⟨119,30,179,189,139⟩, ⟨71,52,68,162,29⟩, ⟨78,122,63,90,173⟩, ⟨127,116,73,186,130⟩, ⟨22,136,10,86,82⟩, ⟨14,37,129,81,99⟩, ⟨95,59,27,74,107⟩, ⟨104,194,35,192,141⟩, ⟨93,24,13,77,53⟩, ⟨102,46,15,75,88⟩, ⟨69,48,64,84,97⟩, ⟨28,166,18,17,195⟩, ⟨76,23,155,85,169⟩, ⟨134,126,80,181,159⟩, ⟨45,70,163,108,170⟩, ⟨50,54,131,178,57⟩, ⟨38,47,110,106,89⟩, ⟨40,112,92,120,124⟩, ⟨125,174,51,183,167⟩, ⟨25,101,66,113,79⟩, ⟨31,72,144,185,62⟩, ⟨26,133,128,103,184⟩, ⟨190,41,43,151,123⟩, ⟨153,114,44,193,118⟩, ⟨160,34,21,67,148⟩, ⟨100,157,61,143,175⟩, ⟨147,56,83,177,109⟩, ⟨39,96,152,150,137⟩, ⟨20,191,55,94,172⟩, ⟨58,149,42,138,111⟩, ⟨121,145,19,117,168⟩, ⟨36,142,12,158,32⟩, ⟨60,115,91,105,161⟩, ⟨146,135,87,188,180⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_38 : EvenPentagonPlan 8 38 :=
  ⟨⟨[⟨63,140,153,185,171⟩, ⟨12,108,107,190,37⟩, ⟨94,10,90,135,59⟩, ⟨92,50,174,189,127⟩, ⟨69,35,41,114,31⟩, ⟨87,58,166,131,180⟩, ⟨36,182,16,38,196⟩, ⟨104,17,111,57,175⟩, ⟨72,120,125,181,136⟩, ⟨154,27,43,82,142⟩, ⟨68,124,75,172,95⟩, ⟨183,13,77,113,160⟩, ⟨15,200,115,168,162⟩, ⟨60,81,78,33,186⟩, ⟨20,30,193,158,85⟩, ⟨191,117,25,146,187⟩, ⟨62,178,66,194,112⟩, ⟨26,89,103,170,48⟩, ⟨52,47,163,67,195⟩, ⟨73,118,80,169,102⟩, ⟨123,24,32,74,105⟩, ⟨177,70,46,165,128⟩, ⟨110,145,19,176,98⟩, ⟨164,144,14,167,155⟩, ⟨101,129,28,159,99⟩, ⟨39,133,148,132,188⟩, ⟨119,34,79,71,161⟩, ⟨106,88,109,151,152⟩, ⟨21,83,134,138,100⟩, ⟨54,40,184,86,192⟩, ⟨42,76,49,116,51⟩, ⟨197,29,126,173,179⟩, ⟨64,97,45,84,122⟩, ⟨44,141,23,143,65⟩, ⟨121,56,53,91,139⟩, ⟨156,93,55,147,157⟩, ⟨130,199,18,198,149⟩, ⟨150,61,22,96,137⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_40 : EvenPentagonPlan 8 40 :=
  ⟨⟨[⟨93,40,131,167,97⟩, ⟨138,11,113,98,164⟩, ⟨41,58,130,172,57⟩, ⟨173,64,66,107,196⟩, ⟨72,12,20,16,88⟩, ⟨65,177,84,168,158⟩, ⟨116,14,178,199,109⟩, ⟨180,69,105,198,156⟩, ⟨62,85,19,18,148⟩, ⟨31,166,45,52,190⟩, ⟨147,127,90,183,181⟩, ⟨186,136,15,192,145⟩, ⟨111,21,171,193,110⟩, ⟨67,92,63,25,197⟩, ⟨68,83,95,120,126⟩, ⟨61,106,96,182,81⟩, ⟨76,46,174,153,143⟩, ⟨176,132,37,140,205⟩, ⟨108,141,55,201,103⟩, ⟨30,204,157,203,188⟩, ⟨210,71,114,187,208⟩, ⟨32,142,117,169,122⟩, ⟨146,36,35,115,102⟩, ⟨34,119,44,13,184⟩, ⟨80,112,179,209,162⟩, ⟨195,38,163,207,189⟩, ⟨47,51,139,159,78⟩, ⟨152,70,43,191,74⟩, ⟨137,42,86,59,206⟩, ⟨165,24,28,161,56⟩, ⟨101,17,144,134,128⟩, ⟨91,54,99,50,194⟩, ⟨149,60,53,175,87⟩, ⟨22,124,155,150,151⟩, ⟨33,129,27,160,29⟩, ⟨49,125,100,170,104⟩, ⟨79,89,73,39,202⟩, ⟨26,123,154,118,185⟩, ⟨121,23,133,200,77⟩, ⟨94,48,75,135,82⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_42 : EvenPentagonPlan 8 42 :=
  ⟨⟨[⟨24,202,50,185,91⟩, ⟨16,177,142,198,137⟩, ⟨144,19,204,174,193⟩, ⟨13,105,180,210,88⟩, ⟨181,87,23,113,178⟩, ⟨110,61,28,95,104⟩, ⟨15,66,34,56,59⟩, ⟨36,165,164,168,197⟩, ⟨176,43,52,82,189⟩, ⟨42,17,200,131,128⟩, ⟨90,96,46,192,40⟩, ⟨203,29,65,89,208⟩, ⟨124,57,72,127,126⟩, ⟨132,166,10,211,97⟩, ⟨167,60,134,191,170⟩, ⟨194,71,18,213,70⟩, ⟨184,68,86,186,152⟩, ⟨74,196,49,199,120⟩, ⟨145,83,22,143,107⟩, ⟨27,30,53,73,37⟩, ⟨98,63,35,102,94⟩, ⟨103,109,172,169,215⟩, ⟨54,92,111,38,219⟩, ⟨58,206,62,214,112⟩, ⟨117,175,45,179,158⟩, ⟨115,44,118,106,171⟩, ⟨220,31,41,76,216⟩, ⟨12,150,32,80,114⟩, ⟨129,51,187,162,205⟩, ⟨64,130,21,25,190⟩, ⟨136,33,147,156,160⟩, ⟨135,154,20,108,201⟩, ⟨26,146,149,182,139⟩, ⟨67,78,151,79,217⟩, ⟨155,14,93,207,55⟩, ⟨47,212,75,116,218⟩, ⟨157,119,48,141,183⟩, ⟨148,39,123,188,122⟩, ⟨121,101,77,138,161⟩, ⟨173,69,100,133,209⟩, ⟨85,153,84,159,163⟩, ⟨81,99,140,125,195⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_44 : EvenPentagonPlan 8 44 :=
  ⟨⟨[⟨44,192,94,193,137⟩, ⟨179,25,78,146,136⟩, ⟨110,160,28,131,167⟩, ⟨103,51,106,170,90⟩, ⟨107,75,157,213,126⟩, ⟨181,141,19,198,143⟩, ⟨222,125,26,218,155⟩, ⟨69,80,46,63,132⟩, ⟨154,149,89,203,189⟩, ⟨11,34,35,27,53⟩, ⟨98,135,33,184,82⟩, ⟨18,114,151,219,64⟩, ⟨128,85,32,45,200⟩, ⟨104,21,175,227,73⟩, ⟨152,59,153,202,162⟩, ⟨115,102,164,220,161⟩, ⟨100,207,38,116,229⟩, ⟨31,208,86,124,201⟩, ⟨81,117,148,224,122⟩, ⟨23,121,14,109,49⟩, ⟨199,68,112,168,211⟩, ⟨139,13,60,140,72⟩, ⟨47,191,48,225,61⟩, ⟨24,22,173,77,142⟩, ⟨12,183,92,66,221⟩, ⟨130,118,158,209,197⟩, ⟨204,43,56,144,159⟩, ⟨91,212,83,180,206⟩, ⟨15,17,205,52,185⟩, ⟨88,84,171,113,230⟩, ⟨39,194,127,182,178⟩, ⟨97,62,156,87,228⟩, ⟨111,65,101,172,105⟩, ⟨176,133,71,163,217⟩, ⟨74,216,41,223,108⟩, ⟨99,215,57,145,226⟩, ⟨20,169,187,190,186⟩, ⟨150,129,54,138,195⟩, ⟨96,40,134,147,123⟩, ⟨196,166,36,210,188⟩, ⟨30,42,76,93,55⟩, ⟨50,119,37,29,177⟩, ⟨58,214,67,165,174⟩, ⟨95,16,79,120,70⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_46 : EvenPentagonPlan 8 46 :=
  ⟨⟨[⟨123,108,99,197,133⟩, ⟨16,135,59,20,190⟩, ⟨142,69,39,129,121⟩, ⟨26,78,63,109,58⟩, ⟨225,45,27,91,206⟩, ⟨15,43,204,67,195⟩, ⟨82,171,71,112,212⟩, ⟨154,35,14,153,50⟩, ⟨60,191,181,198,234⟩, ⟨210,31,120,222,139⟩, ⟨30,151,36,196,21⟩, ⟨46,57,134,127,110⟩, ⟨148,187,97,239,193⟩, ⟨163,92,100,203,152⟩, ⟨158,214,55,192,235⟩, ⟨147,149,105,207,194⟩, ⟨161,205,75,223,218⟩, ⟨131,51,199,141,240⟩, ⟨178,93,94,177,188⟩, ⟨80,219,70,231,138⟩, ⟨22,156,229,186,221⟩, ⟨34,17,228,202,77⟩, ⟨54,125,86,170,95⟩, ⟨126,33,41,115,85⟩, ⟨114,237,42,166,227⟩, ⟨32,13,175,107,113⟩, ⟨29,122,96,62,185⟩, ⟨143,169,124,216,220⟩, ⟨68,10,111,102,87⟩, ⟨53,168,76,89,208⟩, ⟨12,106,183,182,119⟩, ⟨40,150,66,23,233⟩, ⟨155,61,162,140,238⟩, ⟨90,132,79,200,101⟩, ⟨180,179,44,167,236⟩, ⟨74,136,88,215,83⟩, ⟨117,37,232,213,173⟩, ⟨47,118,184,189,160⟩, ⟨224,172,24,209,211⟩, ⟨19,72,137,64,164⟩, ⟨65,56,144,48,217⟩, ⟨73,116,98,128,159⟩, ⟨103,84,38,176,49⟩, ⟨165,104,18,130,157⟩, ⟨174,145,28,201,146⟩, ⟨230,52,25,226,81⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_48 : EvenPentagonPlan 8 48 :=
  ⟨⟨[⟨73,177,135,153,232⟩, ⟨189,167,42,219,179⟩, ⟨229,96,65,172,218⟩, ⟨92,236,72,206,194⟩, ⟨67,12,41,98,22⟩, ⟨15,227,107,154,195⟩, ⟨97,234,57,181,207⟩, ⟨130,143,131,165,239⟩, ⟨180,18,137,93,242⟩, ⟨104,56,89,211,38⟩, ⟨182,58,50,82,208⟩, ⟨198,63,110,233,138⟩, ⟨32,33,105,140,30⟩, ⟨78,46,237,220,141⟩, ⟨228,90,13,171,160⟩, ⟨113,238,28,231,148⟩, ⟨176,199,118,245,248⟩, ⟨102,164,77,129,214⟩, ⟨24,91,20,95,40⟩, ⟨158,162,79,216,183⟩, ⟨68,62,202,108,224⟩, ⟨99,223,71,230,163⟩, ⟨60,59,221,123,217⟩, ⟨111,44,244,149,250⟩, ⟨75,156,145,186,190⟩, ⟨80,64,11,29,126⟩, ⟨27,86,134,192,55⟩, ⟨170,81,127,205,173⟩, ⟨16,152,121,85,204⟩, ⟨34,133,188,168,187⟩, ⟨19,54,197,209,61⟩, ⟨106,43,36,76,109⟩, ⟨115,17,246,166,212⟩, ⟨203,69,114,185,201⟩, ⟨23,21,184,191,37⟩, ⟨45,49,142,26,210⟩, ⟨47,226,74,125,222⟩, ⟨136,215,35,235,151⟩, ⟨147,117,31,120,175⟩, ⟨240,88,14,101,241⟩, ⟨48,169,161,178,200⟩, ⟨94,124,119,112,225⟩, ⟨53,83,66,70,132⟩, ⟨193,87,122,243,159⟩, ⟨39,103,249,144,247⟩, ⟨100,128,84,155,157⟩, ⟨25,213,51,139,150⟩, ⟨52,174,116,146,196⟩],9,10⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_50 : EvenPentagonPlan 8 50 :=
  ⟨⟨[⟨21,235,139,230,165⟩, ⟨152,192,31,242,133⟩, ⟨178,164,73,233,182⟩, ⟨52,260,45,255,102⟩, ⟨80,18,94,146,46⟩, ⟨100,69,236,215,190⟩, ⟨103,13,29,49,96⟩, ⟨42,195,60,191,106⟩, ⟨180,144,16,90,250⟩, ⟨48,147,224,246,173⟩, ⟨30,142,150,119,203⟩, ⟨34,108,120,176,86⟩, ⟨39,126,127,251,41⟩, ⟨118,37,200,167,188⟩, ⟨175,201,107,225,258⟩, ⟨36,132,219,221,166⟩, ⟨57,77,125,32,227⟩, ⟨162,85,50,193,104⟩, ⟨28,116,54,74,124⟩, ⟨23,91,63,65,112⟩, ⟨10,83,134,184,43⟩, ⟨172,161,122,239,216⟩, ⟨105,62,67,64,170⟩, ⟨199,14,256,222,247⟩, ⟨123,19,136,179,99⟩, ⟨109,155,88,214,138⟩, ⟨129,143,208,226,254⟩, ⟨78,38,47,82,81⟩, ⟨163,232,22,207,210⟩, ⟨110,114,55,98,181⟩, ⟨204,84,87,157,218⟩, ⟨186,128,196,257,253⟩, ⟨113,137,240,249,241⟩, ⟨53,115,228,211,185⟩, ⟨189,27,35,156,95⟩, ⟨198,70,17,131,154⟩, ⟨93,159,58,213,97⟩, ⟨223,101,61,245,140⟩, ⟨44,121,243,259,149⟩, ⟨148,145,71,229,135⟩, ⟨40,51,177,117,151⟩, ⟨20,174,59,56,197⟩, ⟨153,111,76,92,248⟩, ⟨24,252,12,220,68⟩, ⟨209,183,15,238,169⟩, ⟨79,26,141,171,75⟩, ⟨234,160,25,202,217⟩, ⟨33,237,168,194,244⟩, ⟨187,66,89,212,130⟩, ⟨72,206,158,205,231⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_54 : EvenPentagonPlan 8 54 :=
  ⟨⟨[⟨28,260,77,186,179⟩, ⟨82,61,240,163,220⟩, ⟨48,264,139,229,222⟩, ⟨204,110,117,185,246⟩, ⟨133,131,165,265,164⟩, ⟨60,62,156,109,169⟩, ⟨173,13,195,115,266⟩, ⟨233,154,10,219,178⟩, ⟨230,47,54,157,174⟩, ⟨26,67,107,114,86⟩, ⟨35,177,18,12,218⟩, ⟨88,66,146,38,262⟩, ⟨203,19,50,16,256⟩, ⟨119,49,31,172,27⟩, ⟨211,83,147,224,217⟩, ⟨189,235,68,238,254⟩, ⟨170,91,34,23,272⟩, ⟨155,250,80,206,279⟩, ⟨123,239,33,150,245⟩, ⟨122,205,175,244,258⟩, ⟨137,149,96,271,111⟩, ⟨72,213,269,278,276⟩, ⟨228,141,42,227,184⟩, ⟨226,145,144,267,248⟩, ⟨20,242,200,188,274⟩, ⟨29,56,160,142,103⟩, ⟨237,59,112,214,194⟩, ⟨113,43,135,140,151⟩, ⟨95,58,183,85,251⟩, ⟨176,199,98,257,216⟩, ⟨168,22,99,275,14⟩, ⟨215,75,25,209,106⟩, ⟨57,39,232,94,234⟩, ⟨21,193,46,208,52⟩, ⟨129,153,212,253,241⟩, ⟨17,130,202,221,128⟩, ⟨70,71,210,249,102⟩, ⟨101,187,93,190,191⟩, ⟨37,159,74,152,118⟩, ⟨36,116,143,255,40⟩, ⟨161,87,24,196,76⟩, ⟨120,53,158,63,268⟩, ⟨136,89,121,198,148⟩, ⟨90,32,231,280,73⟩, ⟨270,125,134,277,252⟩, ⟨44,92,197,132,201⟩, ⟨78,84,243,180,225⟩, ⟨69,108,263,181,259⟩, ⟨97,105,138,104,236⟩, ⟨127,79,81,223,64⟩, ⟨182,162,124,207,261⟩, ⟨167,51,15,192,41⟩, ⟨65,126,30,166,55⟩, ⟨45,100,273,247,171⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_58 : EvenPentagonPlan 8 58 :=
  ⟨⟨[⟨131,153,56,277,63⟩, ⟨97,239,86,237,185⟩, ⟨40,123,254,247,170⟩, ⟨209,286,22,246,271⟩, ⟨107,27,184,226,92⟩, ⟨101,68,279,270,178⟩, ⟨119,161,138,300,118⟩, ⟨21,116,67,176,28⟩, ⟨221,150,57,152,276⟩, ⟨285,35,168,295,193⟩, ⟨252,23,20,100,195⟩, ⟨160,76,73,99,210⟩, ⟨186,31,197,294,120⟩, ⟨145,48,288,292,189⟩, ⟨30,25,248,177,126⟩, ⟨225,102,212,255,284⟩, ⟨233,60,89,174,208⟩, ⟨257,117,42,228,188⟩, ⟨291,39,125,293,162⟩, ⟨50,41,190,236,45⟩, ⟨43,181,159,124,259⟩, ⟨36,245,53,74,260⟩, ⟨87,242,72,235,166⟩, ⟨215,213,139,299,268⟩, ⟨112,196,33,110,231⟩, ⟨142,93,194,296,133⟩, ⟨144,158,34,49,287⟩, ⟨297,17,130,201,243⟩, ⟨137,88,156,249,132⟩, ⟨16,273,24,172,141⟩, ⟨79,267,167,281,232⟩, ⟨227,32,46,165,140⟩, ⟨90,14,179,54,229⟩, ⟨134,103,59,13,283⟩, ⟨234,224,65,282,241⟩, ⟨47,191,111,220,129⟩, ⟨95,198,52,230,115⟩, ⟨58,214,219,217,274⟩, ⟨182,109,98,262,127⟩, ⟨37,192,55,80,204⟩, ⟨216,135,104,253,202⟩, ⟨164,81,26,84,187⟩, ⟨264,96,44,199,205⟩, ⟨29,151,136,66,250⟩, ⟨183,223,113,244,275⟩, ⟨278,71,149,240,258⟩, ⟨128,105,146,114,265⟩, ⟨83,206,62,61,290⟩, ⟨12,203,64,18,261⟩, ⟨218,15,173,143,263⟩, ⟨175,70,122,69,298⟩, ⟨108,238,75,155,266⟩, ⟨10,121,211,91,251⟩, ⟨78,85,82,38,207⟩, ⟨272,200,77,269,280⟩, ⟨180,106,157,289,154⟩, ⟨51,171,94,147,169⟩, ⟨19,222,163,148,256⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_62 : EvenPentagonPlan 8 62 :=
  ⟨⟨[⟨61,248,251,266,294⟩, ⟨268,13,124,97,308⟩, ⟨42,162,211,246,169⟩, ⟨81,318,100,180,319⟩, ⟨41,147,233,280,141⟩, ⟨45,212,262,277,242⟩, ⟨99,18,207,288,36⟩, ⟨87,129,43,126,133⟩, ⟨150,290,88,300,228⟩, ⟨111,127,272,236,274⟩, ⟨26,24,255,157,148⟩, ⟨85,267,172,315,209⟩, ⟨155,231,29,225,190⟩, ⟨183,219,39,201,240⟩, ⟨269,38,173,265,215⟩, ⟨64,73,195,12,320⟩, ⟨59,220,235,301,213⟩, ⟨95,117,218,177,253⟩, ⟨314,52,138,194,310⟩, ⟨151,210,34,292,103⟩, ⟨125,33,174,256,76⟩, ⟨66,275,130,312,159⟩, ⟨224,200,79,244,259⟩, ⟨271,65,83,108,311⟩, ⟨121,22,273,217,199⟩, ⟨50,243,115,264,144⟩, ⟨295,139,131,316,249⟩, ⟨250,164,72,293,193⟩, ⟨106,296,91,184,309⟩, ⟨75,227,31,188,145⟩, ⟨216,245,89,287,263⟩, ⟨152,170,46,286,82⟩, ⟨20,298,54,112,260⟩, ⟨313,57,160,226,304⟩, ⟨289,55,135,247,232⟩, ⟨35,86,143,101,163⟩, ⟨140,70,279,204,285⟩, ⟨23,192,305,297,223⟩, ⟨196,48,93,123,214⟩, ⟨149,191,102,208,234⟩, ⟨119,32,17,40,128⟩, ⟨132,203,71,302,104⟩, ⟨109,241,168,261,257⟩, ⟨51,198,96,178,167⟩, ⟨62,25,146,175,58⟩, ⟨21,154,156,47,284⟩, ⟨237,80,110,136,291⟩, ⟨63,189,114,181,185⟩, ⟨202,10,179,307,84⟩, ⟨105,171,94,92,278⟩, ⟨30,317,16,60,303⟩, ⟨27,258,15,78,222⟩, ⟨44,53,238,153,182⟩, ⟨69,90,122,120,161⟩, ⟨165,137,19,134,187⟩, ⟨239,67,229,281,254⟩, ⟨282,176,77,252,283⟩, ⟨230,74,28,56,276⟩, ⟨14,98,306,197,221⟩, ⟨118,37,68,107,116⟩, ⟨205,206,158,270,299⟩, ⟨166,49,113,186,142⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_66 : EvenPentagonPlan 8 66 :=
  ⟨⟨[⟨249,15,183,236,211⟩, ⟨117,93,102,220,92⟩, ⟨12,212,88,260,52⟩, ⟨32,100,180,130,182⟩, ⟨36,187,43,194,72⟩, ⟨73,226,69,144,224⟩, ⟨136,23,178,19,318⟩, ⟨331,22,84,329,108⟩, ⟨326,26,257,295,314⟩, ⟨159,305,55,338,181⟩, ⟨59,185,196,170,270⟩, ⟨104,33,246,94,289⟩, ⟨79,184,91,334,20⟩, ⟨90,286,174,227,323⟩, ⟨233,156,213,310,292⟩, ⟨62,255,78,114,281⟩, ⟨80,134,110,86,238⟩, ⟨152,280,131,309,254⟩, ⟨193,42,276,209,302⟩, ⟨127,234,82,279,164⟩, ⟨166,265,54,245,240⟩, ⟨107,179,285,320,251⟩, ⟨112,275,222,340,269⟩, ⟨332,176,76,256,328⟩, ⟨34,95,247,327,49⟩, ⟨148,40,121,171,138⟩, ⟨123,116,195,277,157⟩, ⟨140,167,96,337,66⟩, ⟨153,132,135,197,223⟩, ⟨242,37,190,201,268⟩, ⟨288,267,17,308,264⟩, ⟨133,186,24,228,115⟩, ⟨210,41,101,239,113⟩, ⟨118,75,189,70,312⟩, ⟨208,169,77,313,141⟩, ⟨35,206,229,173,297⟩, ⟨106,231,28,29,336⟩, ⟨168,149,139,296,160⟩, ⟨319,322,10,335,316⟩, ⟨248,56,147,244,207⟩, ⟨291,230,46,294,273⟩, ⟨163,203,137,315,188⟩, ⟨97,162,287,216,330⟩, ⟨120,14,172,258,48⟩, ⟨65,232,158,122,333⟩, ⟨165,128,103,271,125⟩, ⟨16,225,155,325,71⟩, ⟨262,300,68,306,324⟩, ⟨98,25,283,263,143⟩, ⟨219,191,192,304,298⟩, ⟨250,282,67,278,321⟩, ⟨53,214,57,63,261⟩, ⟨119,154,44,299,18⟩, ⟨99,217,74,175,215⟩, ⟨274,161,61,237,259⟩, ⟨129,38,142,111,198⟩, ⟨89,58,339,284,202⟩, ⟨30,204,272,205,301⟩, ⟨293,27,21,51,290⟩, ⟨50,253,87,124,266⟩, ⟨252,109,60,221,200⟩, ⟨83,199,13,145,150⟩, ⟨126,45,177,243,105⟩, ⟨85,307,146,235,303⟩, ⟨47,241,81,218,151⟩, ⟨311,31,39,64,317⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plan8_70 : EvenPentagonPlan 8 70 :=
  ⟨⟨[⟨66,251,286,296,307⟩, ⟨277,52,13,284,58⟩, ⟨98,234,100,329,103⟩, ⟨258,176,12,177,269⟩, ⟨43,55,309,95,312⟩, ⟨159,117,230,273,233⟩, ⟨175,238,190,243,360⟩, ⟨51,215,114,37,343⟩, ⟨30,46,259,295,40⟩, ⟨171,69,133,249,124⟩, ⟨229,236,16,134,347⟩, ⟨268,21,10,222,77⟩, ⟨276,198,75,235,314⟩, ⟨262,76,149,350,137⟩, ⟨119,178,56,270,83⟩, ⟨143,299,23,173,292⟩, ⟨320,45,126,188,303⟩, ⟨93,78,121,145,147⟩, ⟨167,138,54,199,160⟩, ⟨225,213,74,237,275⟩, ⟨166,106,191,319,144⟩, ⟨302,61,28,271,120⟩, ⟨325,68,108,339,162⟩, ⟨211,315,113,288,351⟩, ⟨181,207,27,154,261⟩, ⟨49,264,169,327,155⟩, ⟨25,194,20,47,192⟩, ⟨274,65,311,310,340⟩, ⟨183,139,180,205,297⟩, ⟨123,187,247,326,231⟩, ⟨337,182,82,349,252⟩, ⟨330,50,150,345,185⟩, ⟨263,206,70,355,184⟩, ⟨168,73,157,256,142⟩, ⟨241,80,122,332,111⟩, ⟨130,92,316,245,293⟩, ⟨267,34,283,260,324⟩, ⟨63,86,239,36,352⟩, ⟨84,279,135,278,220⟩, ⟨90,29,305,272,152⟩, ⟨53,141,163,298,59⟩, ⟨246,186,62,193,301⟩, ⟨304,99,24,200,227⟩, ⟨64,331,91,242,244⟩, ⟨110,79,294,201,282⟩, ⟨101,127,344,216,356⟩, ⟨31,335,67,254,179⟩, ⟨317,218,115,322,328⟩, ⟨102,112,313,353,174⟩, ⟨118,202,165,257,228⟩, ⟨107,146,287,204,336⟩, ⟨346,48,97,226,265⟩, ⟨153,33,125,26,285⟩, ⟨15,255,318,308,280⟩, ⟨72,232,41,22,323⟩, ⟨89,17,333,85,354⟩, ⟨116,334,35,266,219⟩, ⟨341,38,88,109,358⟩, ⟨32,281,196,203,306⟩, ⟨129,42,290,104,357⟩, ⟨39,172,128,321,18⟩, ⟨14,208,209,131,300⟩, ⟨96,44,164,81,223⟩, ⟨197,289,94,359,221⟩, ⟨210,250,105,348,217⟩, ⟨214,87,195,338,158⟩, ⟨148,60,156,140,224⟩, ⟨57,136,170,151,212⟩, ⟨19,132,342,240,253⟩, ⟨248,71,161,189,291⟩],9,11⟩,
    PentagonPlan.valid_of_check (by decide +kernel), by decide +kernel⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem plans8 (r : ℕ) (early : bounded 8 r) (e6 : ¬(8=6 ∧ r=0))
    (e8 : ¬(8=8 ∧ r=1)) : EvenPentagonPlan 8 r := by
  have list : r=0 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=7 ∨ r=8 ∨ r=9 ∨ r=10 ∨ r=11 ∨ r=12 ∨ r=13 ∨ r=14 ∨ r=15 ∨ r=16 ∨ r=17 ∨ r=18 ∨ r=20 ∨ r=21 ∨ r=22 ∨ r=24 ∨ r=25 ∨ r=26 ∨ r=28 ∨ r=29 ∨ r=30 ∨ r=32 ∨ r=33 ∨ r=34 ∨ r=36 ∨ r=37 ∨ r=38 ∨ r=40 ∨ r=42 ∨ r=44 ∨ r=46 ∨ r=48 ∨ r=50 ∨ r=54 ∨ r=58 ∨ r=62 ∨ r=66 ∨ r=70 := by
    first
    | (simp only [bounded,seed,PentagonTable.limit] at early
       split_ifs at early <;> omega)
    | (unfold bounded seed at early
       rw [show PentagonTable.limit 8 = 14 from rfl] at early
       dsimp only at early
       split_ifs at early <;> omega)
  rcases list with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  exacts [plan8_0, plan8_2, plan8_3, plan8_4, plan8_5, plan8_6, plan8_7, plan8_8, plan8_9, plan8_10, plan8_11, plan8_12, plan8_13, plan8_14, plan8_15, plan8_16, plan8_17, plan8_18, plan8_20, plan8_21, plan8_22, plan8_24, plan8_25, plan8_26, plan8_28, plan8_29, plan8_30, plan8_32, plan8_33, plan8_34, plan8_36, plan8_37, plan8_38, plan8_40, plan8_42, plan8_44, plan8_46, plan8_48, plan8_50, plan8_54, plan8_58, plan8_62, plan8_66, plan8_70]

theorem plans {w r : ℕ} (finite : ∀ s, bounded w s → ¬(w=6 ∧ s=0) → ¬(w=8 ∧ s=1) → EvenPentagonPlan w s) (lo : 4 ≤ w) (hi : w ≤ 8) (e6 : ¬(w=6 ∧ r=0))
    (e8 : ¬(w=8 ∧ r=1)) : EvenPentagonPlan w r := by
  by_cases b : bounded w r
  · exact finite r b e6 e8
  let s := seed w r
  have bound : s ≤ r ∧ 2*(w+5*s+2)-1 ≤ r-s := by unfold bounded at b; dsimp [s]; omega
  have low : bounded w s := by
    left
    interval_cases w <;> simp [s,seed,PentagonTable.limit] <;> split_ifs <;> omega
  have p := finite s low (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs; omega)
    (by rintro ⟨rfl,hs⟩; dsimp [s,seed] at hs; split_ifs at hs <;> omega)
  have cong : (r-s)%4=(2*(w+5*s+2)-1)%4 := by
    dsimp [s,seed] at bound ⊢
    split_ifs at bound ⊢ <;> omega
  have all := p.extend (odd_langford_pentagons (by omega) bound.2 cong)
  simpa only [Nat.add_sub_of_le bound.1] using all

end TwoHams.EvenPentagons
end

open SimpleGraph AlspachConjecture TwoHams
open scoped Classical

theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4 := by
  dsimp only [OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R2_H3_R2_H3_R1_H2_R1_H4_R1_H3_R1.H4]
  intro n ev hn inst w s h lo hi hh total e6 e8
  have finite (a : ℕ) (bd : EvenPentagons.bounded w a) (x : ¬(w=6 ∧ a=0)) (y : ¬(w=8 ∧ a=1)) : EvenPentagonPlan w a := by
    interval_cases w
    · exact EvenPentagons.plans8 a bd x y
  obtain ⟨P,valid,ok⟩ := EvenPentagons.plans finite (by omega) (by omega) e6 e8
  exact P.realizes_even ev hn valid ok hh total
