import Proofs.teichmuller_lift_division

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open MvPolynomial entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions bounded_height_framework_2.V bounded_height_framework_2.V.four_distinct_indices
open bounded_height_framework_2.V.abelian_variety_data (witt_filter_submodule derivation_in_unit_ball)

section Lemmas
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S] {x : η → WittVector p S}

private lemma witt_vector_norm_subadditivity (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) (a b : ℝ) :
    witt_filter_submodule p K n x a * witt_filter_submodule p K n x b ≤ witt_filter_submodule p K n x (a + b) :=
  Submodule.mul_le.mpr fun _ hy _ hz => (hS p K n η S x).2.2.1 a b _ _ hy hz

private lemma valuation_module_product (hS : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2) {T : Submodule K S} {y z : S} {a b d : ℝ}
    (hy : y ∈ T * witt_filter_submodule p K n x a) (hz : z ∈ witt_filter_submodule p K n x b) (hd : a + b ≤ d) :
    y * z ∈ T * witt_filter_submodule p K n x d := by
  have h := Submodule.mul_mem_mul hy hz
  rw [mul_assoc] at h
  exact mul_le_mul_right ((witt_vector_norm_subadditivity hS a b).trans ((hS p K n η S x).1 hd)) T h
end Lemmas

private lemma power_sum_bound_by_ten {X a b : ℕ} (hX : 2 ≤ X) (ha : a ≤ 9) (hb : b ≤ 9) :
    X ^ a + X ^ b ≤ X ^ 10 := by
  have h0 : 0 < X := by omega
  have h1 := Nat.pow_le_pow_right h0 ha
  have h2 := Nat.pow_le_pow_right h0 hb
  have h3 : 2 * X ^ 9 ≤ X ^ 10 := by
    rw [pow_succ X 9, mul_comm (X ^ 9) X]
    exact Nat.mul_le_mul_right _ hX
  omega

theorem main_implication_chain_witt_vector_valuation_filtration_3_2 : abelian_variety_data.witt_filtration_axioms_witt_vector_valuation_filtration_2 → main_division_statement → submodule_membership_statement_witt_vector_valuation_filtration_3 →
    submodule_span_statement → ax_hth_with_units_step_witt_vector_valuation_filtration_3_2 := by
  intro hS h_symplectic_invariance hBe h_is_open_t p _ m Γ θ D k c ε N δ K S ι κ η _ _ _ _ _ _ Q e x u' t u y v w 𝔅 I hΓ hk hQ h_mem_t_3 hδ
    ht hx ratio_le_sum_cross hu hxs unique_derivation_implies_homogeneous_irreducibility h_last_component_16 hI
  obtain ⟨u₁, hu₁, -⟩ := hu.2
  have h_set_eq_singleton : hypothesis_bundle_witt_vector_valuation_filtration_3 p m Γ θ D k c ε N δ Q e x u' t u y v w :=
    ⟨hΓ, hk, hQ, h_mem_t_3, hδ, ht, hx, ratio_le_sum_cross, hu, hxs, unique_derivation_implies_homogeneous_irreducibility⟩
  obtain ⟨M, hsum, hidx, hw, h_det_norm_lower_bound⟩ := h_symplectic_invariance p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w h_set_eq_singleton hu₁
  have ideal_restriction_norm_bound := hBe p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu₁ h_last_component_16
  have h_g_d_c := h_is_open_t p m Γ θ D k c ε N δ K S ι κ η Q e x u' t u u₁ y v w 𝔅 h_set_eq_singleton hu₁ ideal_restriction_norm_bound
  have hδ1 : δ ≤ 1 := by rcases hδ with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
  have h_cast_left : N + δ ≤ k + 1 := by omega
  have h_ball_bound : (θ + 1) * p ^ m = θ * p ^ m + p ^ m := by ring
  have h_span_bound : ((c + k + 2) ^ 5 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  have pow_sum_bound : ((c + k + 2) ^ 6 : ℕ) + ((c + k + 2) ^ 5 : ℕ) ≤ ((c + k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  have h_witness_94 : ((k + 2) ^ 5 : ℕ) + ((k + 2) ^ 5 : ℕ) ≤ ((k + 2) ^ 10 : ℕ) :=
    power_sum_bound_by_ten (by omega) (by norm_num) (by norm_num)
  rw [hsum I hI, Finset.mul_sum]
  refine Submodule.sum_mem _ fun J _ => ?_
  by_cases hM : M J I = 0
  · simp [hM]
  have hJI := hidx J I hM
  by_cases left_kernel_of_one_minus_eps : index p m Γ J < θ * p ^ m
  · apply Submodule.mem_sup_right
    have h1 := ideal_restriction_norm_bound J left_kernel_of_one_minus_eps
    have h2 := hw J I (N + δ) h_cast_left
    rw [mul_left_comm]
    exact valuation_module_product hS h1 h2 (by exact_mod_cast h_span_bound)
  · push_neg at left_kernel_of_one_minus_eps
    have h1 := h_g_d_c J (lt_of_le_of_lt hJI hI)
    have h2 := h_det_norm_lower_bound J I (by omega)
    have h3 := hw J I δ (by omega)
    have hsplit : u.coeff 0 ^ ((N + δ) * p ^ m) *
        ((evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J * M J I) =
        (u.coeff 0 ^ (N * p ^ m) * (evaluated_lifted_polynomial p m Q x u₁ e δ ((θ + 1) * p ^ m + 1)).coeff J) *
          (u.coeff 0 ^ (δ * p ^ m) * M J I) := by
      rw [add_mul, pow_add]; ring
    rw [hsplit]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    rw [← hab, add_mul]
    exact Submodule.add_mem_sup (valuation_module_product hS ha h2 (by exact_mod_cast h_witness_94))
      (valuation_module_product hS hb h3 (by exact_mod_cast pow_sum_bound))

end bounded_height_framework_2.witt_vector_valuation_filtration
