import Proofs.main_approximation_frame
import Proofs.laurent_series_valuation_3

noncomputable section

namespace bounded_height_framework.scheme_height_bounds.main_approximation_theorem

open Module reduced_basis_valuation NumberField special_subvariety_dynamical_conjectures Polynomial Val
open scoped NNReal Classical

namespace vanishing_subalgebra_homomorphism

variable {K : Type} [Field K] [Algebra dual_algebraic_closure_Q K] [alg_closed_char_zero_with_transcendental_ext dual_algebraic_closure_Q K] (hC : conjecture_bundle_reduced_basis_valuation) (Q : valuation_subring_data_reduced_basis_valuation dual_algebraic_closure_Q K)

def rescale_domain : Subalgebra dual_algebraic_closure_Q K where
  carrier := {a | Q.upper_tail_sup 0 a}
  mul_mem' ha hb := by simpa using Q.field_valuation_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio ha hb
  add_mem' ha hb := hC.multiplicative_to_additive_valuation dual_algebraic_closure_Q K Q 0 _ _ ha hb
  algebraMap_mem' c := Q.zero_algebraMap hC.trivial_on_base c

def hom : rescale_domain hC Q →ₐ[dual_algebraic_closure_Q] dual_algebraic_closure_Q where
  toFun a := Q.val a
  map_one' := by simpa using Q.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 1
  map_mul' a b := Q.valuation_val_mul hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx a.2 b.2
  map_zero' := by simpa using Q.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx 0
  map_add' a b := Q.val_add_height_bound_valuation_framework hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx a.2 b.2
  commutes' c := Q.val_algebraMap_eq_id hC.valuation_log_index_multiplicative_height_valuation_decompositio hC.multiplicative_to_additive_valuation hC.trivial_on_base hC.val_residue_approx c

end vanishing_subalgebra_homomorphism

open IntermediateField in
theorem recurrence_implication_chain : recurrence_implication_chain_1 := by
  intro hC T hN K _ _ _ X s b hb w φ hφ Q hQ hn
  obtain ⟨ht, hf, -⟩ := T.index_indicator dual_algebraic_closure_Q K X s b hb
  have hK : X.K Q = 0 := by_contra fun h => hn (hb.restricted_degree Q hQ h)
  have h0 : Q.upper_tail_sup 0 φ := by simpa [hK] using (hC.valuation_ring_membership dual_algebraic_closure_Q K _ φ).1 hφ Q
  refine ⟨h0, ?_⟩
  have : CharZero dual_algebraic_closure_Q⟮X.x⟯ := charZero_of_injective_algebraMap (algebraMap dual_algebraic_closure_Q _).injective
  obtain ⟨e, e0, e1, e2⟩ := hN dual_algebraic_closure_Q⟮X.x⟯ K (φ * minimal_poly_product X b ^ w)
  have t := fun i => (T.polynomial_X_pow_times_renamed dual_algebraic_closure_Q K X s b hb w φ hφ i).1
  simp only [trace_via_adjoin_simple] at t
  have c : ∀ q : dual_algebraic_closure_Q[X], algebraMap dual_algebraic_closure_Q⟮X.x⟯ K (aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) q) = aeval X.x q := fun q => by
    rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have inj : ∀ q q' : dual_algebraic_closure_Q[X], aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) q = aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) q' → q = q' :=
    fun q q' h => transcendental_iff_injective.1 ht (by rw [← c, ← c, h])
  have ex : ∀ j, e j ∈ (aeval (AdjoinSimple.gen dual_algebraic_closure_Q X.x) : dual_algebraic_closure_Q[X] →ₐ[dual_algebraic_closure_Q] _).range := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rcases j.eq_zero_or_pos with rfl | hj
      · exact e0 ▸ one_mem _
      have : e j = (j : dual_algebraic_closure_Q)⁻¹ • (j * e j) := by
        rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul dual_algebraic_closure_Q, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hj.ne'),
          one_smul]
      rw [this, e1]
      exact Subalgebra.smul_mem _ (neg_mem (sum_mem fun i hi => mul_mem (ih i (Finset.mem_range.1 hi)) ⟨_, t _⟩)) _
  simp only [AlgHom.mem_range] at ex
  choose p hp using ex
  refine ⟨fun j => (p j).eval (Q.val X.x), ?_, fun j => ?_, ?_⟩
  · simp [inj (p 0) 1 (by rw [hp, e0, map_one])]
  · simpa [eval_finset_sum] using congrArg (eval (Q.val X.x)) (inj (j * p j)
      (-∑ i ∈ Finset.range j, p i * sqrt_eight_lambda_eta X ((φ * minimal_poly_product X b ^ w) ^ (j - i))) (by
        simp only [map_mul, map_neg, map_sum, map_natCast, hp, t, e1]))
  · let x : vanishing_subalgebra_homomorphism.rescale_domain hC Q := ⟨X.x, hQ⟩
    let y : vanishing_subalgebra_homomorphism.rescale_domain hC Q := ⟨φ, h0⟩
    have : ∑ j ∈ Finset.range (degree_2 X + 1), aeval x (p j) * (y * (∏ i, (x - algebraMap dual_algebraic_closure_Q _ (b i))) ^ w) ^
        (degree_2 X - j) = 0 := by
      refine Subtype.ext (Eq.trans ?_ e2)
      change (vanishing_subalgebra_homomorphism.rescale_domain hC Q).val _ = _
      simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, ← hp,
        Algebra.smul_def, c]
      rfl
    have := congrArg (vanishing_subalgebra_homomorphism.hom hC Q) this
    simp only [map_sum, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, ← aeval_algHom_apply, map_zero,
      coe_aeval_eq_eval] at this
    exact this

end bounded_height_framework.scheme_height_bounds.main_approximation_theorem
