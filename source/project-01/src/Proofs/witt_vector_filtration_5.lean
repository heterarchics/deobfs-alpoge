import Proofs.coefficient_degree_bounds

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule bounded_height_framework_2.algebraic_number_theory_minkowski
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule)
open entropy_decomposition_determinant.probabilistic_independence_bounds (alg_closure)

namespace matrix_step_function_data_structure
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : matrix_step_function_data_structure p α β κ)

private abbrev coeff_invert_map : Option α → WittVector p D.Field := fun o => o.elim D.inverse_denominator_witt D.numerator_witt_in_away

private theorem unfold_witt_vector_filtration_main (b : ℝ) : D.matrix_image b = witt_filter_submodule p (alg_closure p) D.n (coeff_invert_map D) b := rfl

theorem matrix_span_monotone {a b : ℝ} (h : a ≤ b) : D.matrix_image a ≤ D.matrix_image b :=
  (D.witt_vector_ideal_instance p (alg_closure p) D.n (Option α) D.Field (coeff_invert_map D)).1 h

theorem one_in_zero : (1 : D.Field) ∈ D.matrix_image 0 :=
  (D.witt_vector_ideal_instance p (alg_closure p) D.n (Option α) D.Field (coeff_invert_map D)).2.1

theorem supermultiplicative (a b : ℝ) : D.matrix_image a * D.matrix_image b ≤ D.matrix_image (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.witt_vector_ideal_instance p (alg_closure p) D.n (Option α) D.Field (coeff_invert_map D)).2.2.1 a b y z hy hz

section derivation_in_unit_ball
open bounded_height_framework_2.V.abelian_variety_data (derivation_in_unit_ball)
variable {η S : Type} [CommRing S] [Algebra (alg_closure p) S] {x : η → WittVector p S}

private theorem witt_coefficient_monotone {c c' : ℝ} {a : WittVector p S} (h : derivation_in_unit_ball p (alg_closure p) D.n x c a) (hc : c ≤ c') :
    derivation_in_unit_ball p (alg_closure p) D.n x c' a := fun j hj =>
  (D.witt_vector_ideal_instance p (alg_closure p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_vector_map_divisibility_base (w : WittVector p (alg_closure p)) :
    derivation_in_unit_ball p (alg_closure p) D.n x 0 (WittVector.map (algebraMap (alg_closure p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.witt_vector_ideal_instance p (alg_closure p) D.n η S x).2.1

private theorem witt_vector_level_prod {σ : Type} (y : σ → WittVector p S) (hy : ∀ a, derivation_in_unit_ball p (alg_closure p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : derivation_in_unit_ball p (alg_closure p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.witt_vector_ideal_instance p (alg_closure p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem valuation_filter_mv_poly_eval {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, derivation_in_unit_ball p (alg_closure p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (witt_vector_over_Zp p)) (hP : P.totalDegree ≤ M) :
    derivation_in_unit_ball p (alg_closure p) D.n x M (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) y P) := by
  have L := D.witt_vector_ideal_instance p (alg_closure p) D.n η S x
  rw [witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (derivation_in_unit_ball p (alg_closure p) D.n x M) (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (witt_coefficient_monotone D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have total_coeff_degree : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_vector_map_divisibility_base D (P.coeff d)) (witt_vector_level_prod D y hy d Finset.univ)
  exact witt_coefficient_monotone D this (by exact_mod_cast (zero_add _).le.trans total_coeff_degree)

end derivation_in_unit_ball

open bounded_height_framework_2.V.abelian_variety_data (derivation_in_unit_ball) in
theorem ideal_power_membership_bound_witt_vector_filtration_main {b : ℕ} {A : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n (α ⊕ β)} (hA : A ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 b) :
    D.evaluation_hom_ext A ∈ D.matrix_image ((D.N + 1) * b : ℕ) := by
  have L := D.witt_vector_ideal_instance p (alg_closure p) D.n (Option α) D.Field (coeff_invert_map D)
  have h_generic : ∀ a, derivation_in_unit_ball p (alg_closure p) D.n (coeff_invert_map D) 1 (D.numerator_witt_in_away a) := fun a => L.2.2.2.1 (some a)
  have existence_special_eigenvector : ∀ l, derivation_in_unit_ball p (alg_closure p) D.n (coeff_invert_map D) (D.N + 1 : ℕ) (D.evaluation_2 l) := by
    rintro (a | l)
    · exact witt_coefficient_monotone D (h_generic a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (valuation_filter_mv_poly_eval D D.numerator_witt_in_away h_generic (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.evaluation_2 (D.N + 1) b existence_special_eigenvector (Submodule.mem_map_of_mem hA)
  rw [unfold_witt_vector_filtration_main, Nat.cast_mul]
  exact h

open bounded_height_framework_2.V.abelian_variety_data (derivation_in_unit_ball) in
theorem ideal_containment_bound : D.kernel_eval_hom ≤ D.matrix_image (D.N * D.k : ℕ) := by
  have L := D.witt_vector_ideal_instance p (alg_closure p) D.n (Option α) D.Field (coeff_invert_map D)
  have hr : ∀ i, derivation_in_unit_ball p (alg_closure p) D.n (coeff_invert_map D) D.N (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away (D.ρ i)) := fun i =>
    valuation_filter_mv_poly_eval D D.numerator_witt_in_away (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.h_degree_bound_37 i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [unfold_witt_vector_filtration_main]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem ev_map_commute {ι S S' : Type} [CommRing S] [Algebra (alg_closure p) S] [CommRing S'] [Algebra (alg_closure p) S']
    (f : S →ₐ[alg_closure p] S') (z : valuation_ring_structure p ι S) (Q : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n ι) :
    f (ev (alg_closure p) _ z Q) = ev (alg_closure p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem witt_poly_map_commute {σ S S' : Type} [CommRing S] [Algebra (alg_closure p) S] [CommRing S'] [Algebra (alg_closure p) S']
    (f : S →ₐ[alg_closure p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (witt_vector_over_Zp p)) :
    WittVector.map f.toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) z P) =
      witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold witt_eval_hom_witt_vector_polynomial_idioms
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open bounded_height_framework_2.V.abelian_variety_data (derivation_in_unit_ball) in
theorem dep_col_in_span {y : D.Field} (hy : y ∈ D.kernel_eval_hom) (hk : D.k ≤ D.k') :
    ∃ Z : local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α, Z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p _ (alg_closure p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.pullback_hom_alpha Z ∈ D.target_submodule_def := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : valuation_ring_structure p κ (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) := fun i => witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) (teichm_ller_lift p _ (alg_closure p)) (D.ρ i) with hr
  refine ⟨ev (alg_closure p) _ r G, ?_, ?_, ?_⟩
  · have L := D.witt_vector_ideal_instance p (alg_closure p) D.n α (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) (teichm_ller_lift p _ (alg_closure p))
    have opaque_X_property_from_group_data : ∀ i, derivation_in_unit_ball p (alg_closure p) D.n (teichm_ller_lift p _ (alg_closure p)) D.N (r i) := fun i =>
      valuation_filter_mv_poly_eval D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.h_degree_bound_37 i)
    obtain ⟨Z, morphism_evaluation_at_points, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k opaque_X_property_from_group_data (Submodule.mem_map_of_mem hG.2)
    have coroot_commutes_with_other_e : ev (alg_closure p) _ r G = Z := by simpa [ev_teichmuller_id] using he.symm
    rw [coroot_commutes_with_other_e, Nat.cast_mul]
    exact morphism_evaluation_at_points
  · have h := ev_map_commute D (IsScalarTower.toAlgHom (alg_closure p) (local_chart_data_theta_series_lie_algebra (alg_closure p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (alg_closure p) _ _ G = ev (alg_closure p) _ (fun i => witt_eval_hom_witt_vector_polynomial_idioms p (alg_closure p) D.numerator_witt_in_away (D.ρ i)) G
    congr 2
    funext i
    exact witt_poly_map_commute _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) := fun a b h => by
      simpa using h
    have coeff_zero_injective : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) := fun a b h => by
      simpa using h
    have q_exists : ∀ i, bounded_height_framework_2.height_bound_implications.Core.row_index D.n (WittVector.map (pull p (alg_closure p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.eval_map_composite (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, eval_map_composite, extended_polynomial_system, witt_eval_hom_witt_vector_polynomial_idioms, coe_eval₂Hom, eval₂_rename, MvPolynomial.algebraMap_eq]
      exact bounded_height_framework_2.V.number_field_p_adic_transfer.frobenius_twist_valuation_ideal_membership.pull_commutes_with_eval2 D.n _ id (D.ρ i)
    have h := (D.main_existence_result _ hinj).2.2.2.2 _ r D.eval_map_composite D.k coeff_zero_injective q_exists
    exact bounded_height_framework_2.height_bound_implications.filtered_submodule_main_theorem.witt_vector_index_monotone hk _ (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end matrix_step_function_data_structure
end bounded_height_framework_2.witt_vector_valuation_filtration.weight_filtration_arithmetic_bounds
