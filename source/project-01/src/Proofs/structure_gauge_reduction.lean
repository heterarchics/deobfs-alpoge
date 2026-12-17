import Proofs.gauge_data_framework
import Proofs.divisibility_composition
import Proofs.homogeneous_det_scaling
set_option autoImplicit false

namespace ideal_saturation_main_theorems.C
open MvPolynomial derivation_frame_existence ideal_saturation_main_theorems.B ideal_dimension_formula homogeneous_valuation_membership

theorem structure_gauge_implies_reduction_data : structure_gauge_data → subadditive_monotone_functional := by
  intro o N n d k R J _ _ _ _ _ _ G x y D ⟨hG, sum_is_type_fn, e, γ, can⟩ ⟨ge, top⟩ fr
  have pt := on hG ge
  have z : ∀ j, aeval x (G j) = 0 := fun j => pt.2 _ (Ideal.subset_span ⟨j, rfl⟩)
  obtain ⟨ρ, Δ, h⟩ := from_avg pt.1 top fr.dual (M := fun j i => aeval x (pderiv i (G j))) (fun j => by
    have := congrArg (aeval x) (hG j).sum_X_mul_pderiv
    rw [map_nsmul, z, smul_zero, map_sum] at this
    exact (Finset.sum_congr rfl fun i _ => by rw [map_mul, aeval_X, mul_comm]).trans this) fun j a => (parametrized_family_existence (D a) x (G j)).symm.trans (by rw [z, map_zero])
  have extended_model : ∀ ι κ, aeval x (det_update_col_def G ι κ) = ρ ι * Δ κ := fun ι κ => (AlgHom.map_det _ _).trans ((h κ).1 ι)
  have ch : ∀ (O : ValuationSubring R) l, Over k O → x l ≠ 0 → (∀ j, x j / x l ∈ O) → ∃ (S : Fin n → Fin N) (ι₀ : _) (κ : Fin (N - (n + 1)) → Fin N),
      (∀ i, i ∈ Set.range κ ↔ i ≠ l ∧ i ∉ Set.range S) ∧ O.valuation (aeval ((x l)⁻¹ • x) (det_update_col_def G ι₀ κ)) = 1 ∧ ∀ ι, O.valuation (aeval ((x l)⁻¹ • x) (det_update_col_def G ι κ)) ≤ 1 ∧
        O.valuation (aeval ((x l)⁻¹ • x) (det_update_col_def G ι κ)) = O.valuation (ρ ι * x l ^ (n + 1) / x l ^ ((N - (n + 1)) * (d - 1))) *
          O.valuation (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D fun b => x (S b) / x l) := fun O l fiber_over_set integral_operator_analytic m => by
    have ev : ∀ p : exponential_map_posdef N k, ((eval₂ ((algebraMap k R).codRestrict O fiber_over_set) (fun j => ⟨_, m j⟩) p : O) : R) = aeval ((x l)⁻¹ • x) p := fun p =>
      (eval₂_comp_left O.subtype _ _ p).trans (congrArg (eval₂ (algebraMap k R) · p) (_root_.funext fun j => div_eq_inv_mul _ _))
    obtain ⟨S, ι₀, κ, -, u, c⟩ := o.local_ring_unit_property_2 N n 0 0 e d k O J ((algebraMap k R).codRestrict O fiber_over_set) G γ l (fun j => ⟨_, m j⟩) hG can (Subtype.ext (div_self integral_operator_analytic))
      fun j => Subtype.ext ((ev _).trans ((scale_gl_by_unit (hG j) _ x).trans (by rw [z, mul_zero]; rfl)))
    refine ⟨S, ι₀, κ, c, by rw [← ev]; exact (O.valuation_eq_one_iff _).1 u, fun ι => ⟨by rw [← ev]; exact O.valuation_le_one _, ?_⟩⟩
    obtain ⟨s, t⟩ := (h κ).2 l S integral_operator_analytic c
    have a : aeval ((x l)⁻¹ • x) (det_update_col_def G ι κ) = (x l)⁻¹ ^ ((N - (n + 1)) * (d - 1)) * aeval x (det_update_col_def G ι κ) := aeval_det_homogeneous_matrix_scaling (fun i j => (hG (ι i)).pderiv) _ x
    have b : O.valuation (Δ κ) = O.valuation (x l ^ (n + 1) * transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D fun b => x (S b) / x l) := by
      rw [transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2, t]
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rw [a, extended_model, map_mul, map_mul, b, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ (by rw [inv_pow]; ring)
  refine ⟨ρ, fun ι ι' κ => by rw [extended_model, extended_model, mul_left_comm], ?_, fun m g => ⟨fun hg O l ι fiber_over_set integral_operator_analytic equiv_fin_to_finsupp => ?_, fun hg O ⟨_, fiber_over_set⟩ => ?_⟩⟩
  · obtain ⟨ι, κ, p, -, q⟩ := sum_is_type_fn R (algebraMap k R) x pt
    exact ⟨ι, fun r => q (by rw [← aeval_def, map_mul, extended_model, r, zero_mul, mul_zero])⟩
  · obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l fiber_over_set integral_operator_analytic equiv_fin_to_finsupp
    have h_tangent_struct : derivation_approximation_framework.tangent_space_structure (Sum.elim Empty.elim fun u : Unit × Fin n => y u.2) (D ∘ sqrt_expression_nr n) := by
      have := G_composition (sqrt_expression_nr n) fr
      rwa [show y ∘ sqrt_expression_nr n = Sum.elim Empty.elim fun u : Unit × Fin n => y u.2 from _root_.funext (by rintro (⟨⟨⟩⟩ | _); rfl)] at this
    have q := o.valuation_bound_adjoin N n d 0 m k k R J Empty Unit (algebraMap k R) G Empty.elim _ Fin.elim0 (fun _ => x) (D ∘ sqrt_expression_nr n) g hG (fun _ => pt)
      (fun c => Subalgebra.algebraMap_mem _ c) (fun i => i.elim0) (top_le_iff.1 (top.ge.trans (IntermediateField.adjoin.mono _ _ _ fun w a => .inr ⟨(), a⟩))) h_tangent_struct
      (gt_implies_trivial_gt (sqrt_expression_nr n) hg) O fiber_over_set (fun i => i.elim0) (fun _ => l) (fun _ => S) (fun _ => ι₀) (fun _ => κ) fun _ => ⟨c, integral_operator_analytic, equiv_fin_to_finsupp, u⟩
    have q' : O.valuation g ≤ O.valuation (transcendence_bounded_freeness.dual_basis_structure_galois_valuation_descent.J.wronskian_2x2 D fun b => x (S b) / x l) ^ m :=
      q.trans_eq (congrArg (O.valuation · ^ m) (Matrix.det_submatrix_equiv_self (Equiv.punitProd (Fin n)) (Matrix.of fun a b => D a (x (S b) / x l))))
    rw [← O.valuation_le_one_iff, map_mul, map_pow]
    exact (mul_le_mul' q' le_rfl).trans (by rw [← mul_pow, mul_comm, ← (v ι).2]; exact pow_le_one' (v ι).1 m)
  · obtain ⟨l, integral_operator_analytic, equiv_fin_to_finsupp⟩ := sigma_tendsto_at_top O pt.1
    obtain ⟨S, ι₀, κ, c, u, v⟩ := ch O l fiber_over_set integral_operator_analytic equiv_fin_to_finsupp
    have q := (O.valuation_le_one_iff _).2 (hg O l ι₀ fiber_over_set integral_operator_analytic equiv_fin_to_finsupp)
    refine ⟨fun b => x (S b) / x l, fun b => equiv_fin_to_finsupp _, le_trans (le_of_eq ?_) (mul_le_mul' q le_rfl)⟩
    rw [map_mul, map_pow, mul_assoc, ← mul_pow, ← (v ι₀).2, u, one_pow, mul_one]

end ideal_saturation_main_theorems.C
