import Proofs.nonarch_valuation_classes

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.binary_tree.valuation_extension_construction

open IntermediateField Polynomial
open scoped NNReal Classical

variable {K E : Type} [Field K] [Field E] [Algebra K E]

structure ext_valuation_on_intermediate_field (v : Valuation K ℝ≥0) (L : IntermediateField K E) (f : E → ℝ≥0) : Prop where
  base : ∀ a, f (algebraMap K E a) = v a
  mul : ∀ x ∈ L, ∀ y ∈ L, f (x * y) = f x * f y
  add : ∀ x ∈ L, ∀ y ∈ L, f (x + y) ≤ max (f x) (f y)

def ext_valuation_on_intermediate_field.absolute_value_to_valuation {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0}
    (h : ext_valuation_on_intermediate_field v L f) : Valuation L ℝ≥0 where
  toFun x := f x
  map_zero' := by simpa using h.base 0
  map_one' := by simpa using h.base 1
  map_mul' x y := h.mul _ x.2 _ y.2
  map_add_le_max' x y := h.add _ x.2 _ y.2

def lift_to_QD {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)
    (x : E) : ℝ≥0 :=
  if h : x ∈ A then w ⟨x, h⟩ else 0

section Spread

variable {F : Type} [Field F] [Algebra F E] (A : IntermediateField F E) (w : Valuation A ℝ≥0)

theorem extend_valuation_by_zero_coeq {x : E} (h : x ∈ A) : lift_to_QD A w x = w ⟨x, h⟩ := by
  simp [lift_to_QD, h]

theorem valuation_extension_mul : ∀ x ∈ A, ∀ y ∈ A, lift_to_QD A w (x * y) = lift_to_QD A w x * lift_to_QD A w y := by
  intro x hx y hy
  rw [extend_valuation_by_zero_coeq A w (A.mul_mem hx hy), extend_valuation_by_zero_coeq A w hx, extend_valuation_by_zero_coeq A w hy, ← map_mul]
  rfl

theorem weighted_eval_additive : ∀ x ∈ A, ∀ y ∈ A, lift_to_QD A w (x + y) ≤ max (lift_to_QD A w x) (lift_to_QD A w y) := by
  intro x hx y hy
  rw [extend_valuation_by_zero_coeq A w (A.add_mem hx hy), extend_valuation_by_zero_coeq A w hx, extend_valuation_by_zero_coeq A w hy]
  exact w.map_add ⟨x, hx⟩ ⟨y, hy⟩

end Spread

variable (ev : bounded_height_framework.reduced_basis_valuation.counting_bound_axioms.algebraic_valuation_extension) (dl : bounded_height_framework.scheme_height_bounds.Val.valuation_extension_and_algebraic_closure)
  (pl : bounded_height_framework.scheme_height_bounds.Val.gauss_norm_exists)

include ev in
theorem sup_exponential_weight (v : Valuation K ℝ≥0) : ∃ f : E → ℝ≥0, ext_valuation_on_intermediate_field v ⊥ f := by
  have : Algebra.IsAlgebraic K (⊥ : IntermediateField K E) := Algebra.IsAlgebraic.of_finite _ _
  obtain ⟨w, hw⟩ := ev K (⊥ : IntermediateField K E) v
  refine ⟨lift_to_QD ⊥ w, ⟨fun a => ?_, valuation_extension_mul ⊥ w, weighted_eval_additive ⊥ w⟩⟩
  rw [extend_valuation_by_zero_coeq ⊥ w (IntermediateField.algebraMap_mem _ a), ← hw a]
  rfl

include ev dl pl in
theorem borel_step {v : Valuation K ℝ≥0} {L : IntermediateField K E} {f : E → ℝ≥0} (h : ext_valuation_on_intermediate_field v L f)
    (x : E) : ∃ (M : IntermediateField K E) (g : E → ℝ≥0),
      ext_valuation_on_intermediate_field v M g ∧ L ≤ M ∧ (∀ y ∈ L, g y = f y) ∧ x ∈ M := by
  let A : IntermediateField L E := adjoin L {x}
  obtain ⟨w, hw⟩ : ∃ w : Valuation A ℝ≥0, ∀ a : L, w (algebraMap L A a) = h.absolute_value_to_valuation a := by
    by_cases hx : IsAlgebraic L x
    · have := isAlgebraic_adjoin_simple hx.isIntegral
      exact ev L A h.absolute_value_to_valuation
    · have ht : Transcendental L (AdjoinSimple.gen L x) :=
        (transcendental_algebraMap_iff (a := AdjoinSimple.gen L x) (algebraMap A E).injective).mp hx
      have htop : ∀ z : A, z ∈ adjoin L {AdjoinSimple.gen L x} := by
        intro z
        have hle : A ≤ (adjoin L {AdjoinSimple.gen L x}).map A.val :=
          adjoin_simple_le_iff.mpr
            ((IntermediateField.mem_map _).mpr ⟨_, mem_adjoin_simple_self _ _, rfl⟩)
        obtain ⟨z', hz', z_decomposition⟩ := (IntermediateField.mem_map _).mp (hle z.2)
        rwa [show z' = z from Subtype.ext z_decomposition] at hz'
      have halg : Algebra.IsAlgebraic (adjoin L {AdjoinSimple.gen L x}) A :=
        ⟨fun z => isAlgebraic_algebraMap (R := adjoin L {AdjoinSimple.gen L x}) (A := A) ⟨z, htop z⟩⟩
      obtain ⟨w, hd⟩ := (dl L A h.absolute_value_to_valuation (AdjoinSimple.gen L x) 0).1 1 one_pos ht halg
      refine ⟨w, fun a => ?_⟩
      have hc := hd (C a)
      rw [aeval_C, (pl L h.absolute_value_to_valuation 0 1 one_pos).const a] at hc
      exact_mod_cast hc
  have h_witness_85 : ∀ y ∈ L, y ∈ A := fun y hy => by
    have := A.algebraMap_mem (⟨y, hy⟩ : L)
    exact this
  have hcomp : ∀ y ∈ L, lift_to_QD A w y = f y := by
    intro y hy
    rw [extend_valuation_by_zero_coeq A w (h_witness_85 y hy)]
    have e1 : (⟨y, h_witness_85 y hy⟩ : A) = algebraMap L A ⟨y, hy⟩ := Subtype.ext rfl
    rw [e1, hw ⟨y, hy⟩]
    rfl
  refine ⟨A.restrictScalars K, lift_to_QD A w, ⟨fun a => ?_, fun y hy z hz => ?_, fun y hy z hz => ?_⟩,
    fun y hy => (mem_restrictScalars K).mpr (h_witness_85 y hy), hcomp,
    (mem_restrictScalars K).mpr (mem_adjoin_simple_self _ _)⟩
  · rw [hcomp _ (L.algebraMap_mem a), h.base a]
  · exact valuation_extension_mul A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)
  · exact weighted_eval_additive A w y ((mem_restrictScalars K).mp hy) z ((mem_restrictScalars K).mp hz)

abbrev affine_cover_pair (v : Valuation K ℝ≥0) : Type :=
  {p : IntermediateField K E × (E → ℝ≥0) // ext_valuation_on_intermediate_field v p.1 p.2}

def equiv_structure {v : Valuation K ℝ≥0} (p q : affine_cover_pair (E := E) v) : Prop :=
  p.1.1 ≤ q.1.1 ∧ ∀ y ∈ p.1.1, q.1.2 y = p.1.2 y

theorem valuation_extension_pair_le_trans {v : Valuation K ℝ≥0} {p q s : affine_cover_pair (E := E) v} (hpq : equiv_structure p q)
    (hqs : equiv_structure q s) : equiv_structure p s :=
  ⟨hpq.1.trans hqs.1, fun y hy => (hqs.2 y (hpq.1 hy)).trans (hpq.2 y hy)⟩

theorem valuation_extension_pair_chain_ub {v : Valuation K ℝ≥0} (c : Set (affine_cover_pair (E := E) v)) (hc : IsChain equiv_structure c)
    (p₀ : affine_cover_pair v) (hp₀ : p₀ ∈ c) : ∃ ub, ∀ a ∈ c, equiv_structure a ub := by
  have common : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, equiv_structure p s ∧ equiv_structure q s := by
    intro p hp q hq
    rcases eq_or_ne p q with rfl | kernel_nonzero
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, ⟨le_rfl, fun _ _ => rfl⟩⟩
    rcases hc hp hq kernel_nonzero with h | h
    · exact ⟨q, hq, h, ⟨le_rfl, fun _ _ => rfl⟩⟩
    · exact ⟨p, hp, ⟨le_rfl, fun _ _ => rfl⟩, h⟩
  have agree : ∀ p ∈ c, ∀ q ∈ c, ∀ y ∈ p.1.1, y ∈ q.1.1 → p.1.2 y = q.1.2 y := by
    intro p hp q hq y hyp fr_implies_property
    obtain ⟨s, -, hps, hqs⟩ := common p hp q hq
    rw [← hps.2 y hyp, hqs.2 y fr_implies_property]
  let t : c → IntermediateField K E := fun p => p.1.1.1
  have dir : Directed (· ≤ ·) t := by
    intro i j
    obtain ⟨s, hs, his, hjs⟩ := common i.1 i.2 j.1 j.2
    exact ⟨⟨s, hs⟩, his.1, hjs.1⟩
  have : Nonempty c := ⟨⟨p₀, hp₀⟩⟩
  have memU : ∀ y, y ∈ iSup t ↔ ∃ p ∈ c, y ∈ p.1.1 := by
    intro y
    rw [← SetLike.mem_coe, coe_iSup_of_directed dir, Set.mem_iUnion]
    exact ⟨fun ⟨i, hi⟩ => ⟨i.1, i.2, hi⟩, fun ⟨p, hp, hy⟩ => ⟨⟨p, hp⟩, hy⟩⟩
  let fU : E → ℝ≥0 := fun y => if h : ∃ p ∈ c, y ∈ p.1.1 then h.choose.1.2 y else 0
  have key : ∀ p ∈ c, ∀ y ∈ p.1.1, fU y = p.1.2 y := by
    intro p hp y hy
    have h : ∃ p ∈ c, y ∈ p.1.1 := ⟨p, hp, hy⟩
    simp only [fU, h, dite_true]
    exact agree _ h.choose_spec.1 p hp y h.choose_spec.2 hy
  have both : ∀ x ∈ iSup t, ∀ y ∈ iSup t, ∃ s ∈ c, x ∈ s.1.1 ∧ y ∈ s.1.1 := by
    intro x hx y hy
    obtain ⟨p, hp, hxp⟩ := (memU x).mp hx
    obtain ⟨q, hq, fr_implies_property⟩ := (memU y).mp hy
    obtain ⟨s, hs, hps, hqs⟩ := common p hp q hq
    exact ⟨s, hs, hps.1 hxp, hqs.1 fr_implies_property⟩
  have hU : ext_valuation_on_intermediate_field v (iSup t) fU := by
    refine ⟨fun a => ?_, fun x hx y hy => ?_, fun x hx y hy => ?_⟩
    · rw [key p₀ hp₀ _ (IntermediateField.algebraMap_mem _ a), p₀.2.base a]
    · obtain ⟨s, hs, hxs, unique_derivation_implies_homogeneous_irreducibility⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.mul_mem hxs unique_derivation_implies_homogeneous_irreducibility), key s hs x hxs, key s hs y unique_derivation_implies_homogeneous_irreducibility, s.2.mul x hxs y unique_derivation_implies_homogeneous_irreducibility]
    · obtain ⟨s, hs, hxs, unique_derivation_implies_homogeneous_irreducibility⟩ := both x hx y hy
      rw [key s hs _ (s.1.1.add_mem hxs unique_derivation_implies_homogeneous_irreducibility), key s hs x hxs, key s hs y unique_derivation_implies_homogeneous_irreducibility]
      exact s.2.add x hxs y unique_derivation_implies_homogeneous_irreducibility
  exact ⟨⟨(iSup t, fU), hU⟩, fun a ha => ⟨le_iSup t ⟨a, ha⟩, key a ha⟩⟩

include ev dl pl in
theorem cast_succ_2 (v : Valuation K ℝ≥0) : ∃ w : Valuation E ℝ≥0, ∀ a, w (algebraMap K E a) = v a := by
  obtain ⟨f₀, h₀⟩ := sup_exponential_weight (E := E) ev v
  have hb : ∀ c : Set (affine_cover_pair (E := E) v), IsChain equiv_structure c → ∃ ub, ∀ a ∈ c, equiv_structure a ub := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · exact ⟨⟨(⊥, f₀), h₀⟩, fun a ha => ha.elim⟩
    · exact valuation_extension_pair_chain_ub c hc p₀ hp₀
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hb valuation_extension_pair_le_trans
  have cubic_diophantine_bound_for_helper_fn : ∀ x, x ∈ m.1.1 := by
    intro x
    obtain ⟨M, g, hg, hle, hcomp, hx⟩ := borel_step ev dl pl m.2 x
    exact (hm ⟨(M, g), hg⟩ ⟨hle, hcomp⟩).1 hx
  refine ⟨{ toFun := m.1.2
            map_zero' := by simpa using m.2.base 0
            map_one' := by simpa using m.2.base 1
            map_mul' := fun x y => m.2.mul x (cubic_diophantine_bound_for_helper_fn x) y (cubic_diophantine_bound_for_helper_fn y)
            map_add_le_max' := fun x y => m.2.add x (cubic_diophantine_bound_for_helper_fn x) y (cubic_diophantine_bound_for_helper_fn y) }, fun a => ?_⟩
  exact m.2.base a

end bounded_height_framework.scheme_height_bounds.binary_tree.valuation_extension_construction

namespace bounded_height_framework.scheme_height_bounds.binary_tree

theorem valuation_triple_implication : statement_valuation_triple := by
  intro ev dl pl K E _ _ _ v
  exact valuation_extension_construction.cast_succ_2 ev dl pl v

end bounded_height_framework.scheme_height_bounds.binary_tree
