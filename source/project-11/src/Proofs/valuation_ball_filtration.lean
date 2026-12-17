import Proofs.graded_ideal_witt_constructions
section

noncomputable section
namespace multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial

section
variable (p : ℕ) [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem filtration_monotone_height_and_lattice_definitions_3 {γ γ' : ℝ} (h : γ ≤ γ') : weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ ≤ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ' :=
  fun _ hQ => mem_closed_sublevel_iff.2 fun a ha => (mem_closed_sublevel_iff.1 hQ a ha).trans h

private theorem constant_in_filtration_height_and_lattice_definitions {γ : ℝ} (hγ : 0 ≤ γ) (k : K) : (C k : computable_with_exp_bound K dep) ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 γ := by
  refine mem_closed_sublevel_iff.2 fun a ha => ?_
  rw [C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  simpa [field_extension_degree] using hγ

private theorem product_in_valuation_ball_witt_vector_filtration_2 {α : Type} (s : Finset α) (f : α → computable_with_exp_bound K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (γ i)) : ∏ i ∈ s, f i ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (∑ i ∈ s, γ i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using constant_in_filtration_height_and_lattice_definitions p le_rfl (1 : K)
  · intro a s ha ih h
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_valuation_set_graded_ideal_witt_constructions_2 (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem
        hi))

private theorem mul_ideal_valuation_ball (J : Submodule K (computable_with_exp_bound K dep)) {D e D' : ℝ} (hle : D + e ≤ D') {z
    y : computable_with_exp_bound K dep}
    (hz : z ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 e) (hy : y ∈ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) : z * y ∈ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D' := by
  have left_kernel_of_one_minus_eps : J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ≤ (J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D').comap (LinearMap.mulLeft K z) := by
    refine Submodule.mul_le.2 fun j hj q hq => Submodule.mem_comap.2 ?_
    rw [LinearMap.mulLeft_apply, mul_left_comm, mul_comm z q]
    exact Submodule.mul_mem_mul hj (filtration_monotone_height_and_lattice_definitions_3 p hle (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hq hz))
  exact Submodule.mem_comap.1 (left_kernel_of_one_minus_eps hy)

theorem generalized_balls_submodule_bound {τ : Type} [Fintype τ] [DecidableEq τ] (J : Submodule K (computable_with_exp_bound K
    dep))
    (v A : τ → computable_with_exp_bound K dep) (G : τ → ℕ) (T : ℕ) (c : K) (hc : c ≠ 0) (boolean_component_weight : ∀ g, v g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hA : ∀ g, A g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 1)
    (hrel : (∑ g, A g * ∏ g' ∈ Finset.univ.erase g, v g' ^ G g') - C c ∈ J) {P : computable_with_exp_bound K dep} {D : ℝ}
    (hP0 : P ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D)
    (hP : ∀ g, P ∈ Submodule.span K {v g ^ (G g * T)} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 D) :
    P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + Fintype.card τ * T * (1 + ∑
        g, G g)) ⊔
      J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (D + Fintype.card τ * T * (1 + ∑ g, G g)) := by
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + ∑ g, (G g : ℝ) := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = Fintype.card τ * T := ⟨_, rfl⟩
  have complexification_tensor_lift : 1 ≤ L := by
    have : (0 : ℝ) ≤ ∑ g, (G g : ℝ) := Finset.sum_nonneg fun g _ => Nat.cast_nonneg _
    rw [hL]; linarith
  have he : D + (n : ℝ) * L = D + Fintype.card τ * T * (1 + ∑ g, G g) := by
    rw [hn, hL]; push_cast; ring
  rw [← he]
  obtain ⟨e, coroot_commutes_with_other_e⟩ : ∃ e : ℝ, e = D + (n : ℝ) * L := ⟨_, rfl⟩
  rw [← coroot_commutes_with_other_e]
  have h_sigma_eval_sub : D ≤ e := by
    have : (0 : ℝ) ≤ n * L := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [coroot_commutes_with_other_e]; linarith
  rcases isEmpty_or_nonempty τ with hτ | hτ
  · have h_divisibility_2 : C c ∈ J := by simpa using hrel
    have hPc : C c * (c⁻¹ • P)    = P := by
      rw [mul_smul_comm, C_mul',  smul_smul, inv_mul_cancel₀ hc, one_smul]
    refine Submodule.mem_sup_right ?_
    rw [← hPc]
    exact Submodule.mul_mem_mul   h_divisibility_2 (filtration_monotone_height_and_lattice_definitions_3 p h_sigma_eval_sub (Submodule.smul_mem _ _ hP0))
  obtain ⟨W, h_span⟩ : ∃ W : τ → computable_with_exp_bound K dep, W = fun g => ∏ g' ∈ Finset.univ.erase g, v g' ^ G g' :=
      ⟨_, rfl⟩
  obtain ⟨S, h_s_def_3⟩ : ∃ S : computable_with_exp_bound K dep, S = ∑ g, A g * W g := ⟨_, rfl⟩
  have aeval_root_zero : S - C c ∈ J := by rw [h_s_def_3, h_span]; exact hrel
  have aeval_sum_elim_eq : ∀ g, W g * v g ^ G g = ∏ g', v g' ^ G g' := by
    intro g; rw [h_span]; exact Finset.prod_erase_mul _ _ (Finset.mem_univ g)
  have hW : ∀ g, W g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (L - 1) := by
    intro g
    rw [h_span]
    refine filtration_monotone_height_and_lattice_definitions_3 p ?_ (product_in_valuation_ball_witt_vector_filtration_2 p (Finset.univ.erase g) (fun g' => v g' ^ G g')
      (fun g' => (G g' : ℝ) * 1) fun g' _ => pow_mem_valuation_set_graded_ideal_witt_constructions_2 (boolean_component_weight g') (G g'))
    simp only [mul_one]
    rw [hL, add_sub_cancel_left]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ =>
        Nat.cast_nonneg _
  have h_w_bound : ∀ g, A g * W g ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 L := by
    intro g
    have h := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (hA g) (hW g)
    rwa [show (1 : ℝ) + (L - 1) = L by ring] at h
  have hS : S ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 L := by rw [h_s_def_3]; exact sum_mem fun g _ => h_w_bound g
  obtain ⟨R, r_def⟩ : ∃ R : computable_with_exp_bound K dep, R = ∑ i ∈ Finset.range n, S ^ i * C c ^ (n - 1 - i) := ⟨_, rfl⟩
  have h_geom_sum : R * (S - C c) = S ^ n - C c ^ n := by rw [r_def]; exact geom_sum₂_mul S (C c) n
  have hR : R ∈ weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 (n * L) := by
    rw [r_def]
    refine sum_mem fun i hi => ?_
    have h1 := mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 hS i) (constant_in_filtration_height_and_lattice_definitions p (dep := dep) le_rfl (c ^ (n - 1 - i)))
    rw [add_zero, map_pow] at h1
    refine filtration_monotone_height_and_lattice_definitions_3 p ?_ h1
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (by linarith)
  have left_kernel_of_one_minus_eps : (S ^ n - C c ^ n) * P ∈ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 e := by
    rw [← h_geom_sum, show R * (S - C c) * P = (S - C c) * (R * P) by ring]
    exact Submodule.mul_mem_mul aeval_root_zero (filtration_monotone_height_and_lattice_definitions_3 p (by rw [coroot_commutes_with_other_e]; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 hR hP0))
  have hSn : S ^ n * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 e ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2 p dep
      K 1 e := by
    rw [h_s_def_3, Finset.sum_pow', Finset.sum_mul]
    refine sum_mem fun φ _ => ?_
    obtain ⟨g, hg⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (f := φ) (n := T)
      (by rw [Fintype.card_fin, hn])
    obtain ⟨F, closure_image_x, h_card_le_g⟩ := Finset.exists_subset_card_eq hg
    have hFg : ∀ i ∈ F, φ i = g := fun i hi => (Finset.mem_filter.1 (closure_image_x hi)).2
    have h_dual_compat : ∏ i ∈ F, A (φ i) * W (φ i) = (A g * W g) ^ T := by
      rw [← h_card_le_g, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun i hi => by rw [hFg i hi]
    have hcard : (T : ℝ) + (Fᶜ.card : ℝ) = n := by
      have h := Finset.card_add_card_compl F
      rw [h_card_le_g, Fintype.card_fin] at h
      exact_mod_cast h
    have scaled_bound_lower : (n : ℝ) * L = T * L + Fᶜ.card * L := by rw [← hcard]; ring
    have h_tl_upper_bound : (T : ℝ) * 1 ≤ T * L := mul_le_mul_of_nonneg_left complexification_tensor_lift (Nat.cast_nonneg T)
    have hQ := product_in_valuation_ball_witt_vector_filtration_2 p Fᶜ (fun i => A (φ i) * W (φ i)) (fun _ => L) fun i _ => h_w_bound (φ i)
    rw [Finset.sum_const, nsmul_eq_mul] at hQ
    rw [← Finset.prod_mul_prod_compl F, h_dual_compat]
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.1 (hP g)
    obtain ⟨q, hq, q_pair⟩ := Submodule.mem_span_singleton_mul.1 hx
    rw [← hxy, ← q_pair, mul_add]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [show (A g * W g) ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * (v g ^ (G g * T) * q) =
          (W g * v g ^ G g) ^ T * (A g ^ T * (∏ i ∈ Fᶜ, A (φ i) * W (φ i)) * q) by
              rw [pow_mul]; ring, aeval_sum_elim_eq g]
      refine Submodule.mem_span_singleton_mul.2 ⟨_, filtration_monotone_height_and_lattice_definitions_3 p ?_ (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2
          (hA g) T) hQ) hq), rfl⟩
      rw [coroot_commutes_with_other_e]; linarith
    · exact mul_ideal_valuation_ball p J (by rw [coroot_commutes_with_other_e]; linarith) (mul_mem_valuation_set_graded_ideal_witt_constructions_2 (pow_mem_valuation_set_graded_ideal_witt_constructions_2 (h_w_bound g) T) hQ) hy
  have derivation_valuation_transfer_from_hypotheses : C (c ^ n) * P = S ^ n * P - (S ^ n - C c ^ n) * P := by rw [map_pow]; ring
  have hmem : C (c ^ n) * P ∈ Submodule.span K {(∏ g, v g ^ G g) ^ T} * weight_le_submodule_graded_ideal_witt_constructions_2 p dep K 1 e ⊔ J * weight_le_submodule_graded_ideal_witt_constructions_2
      p dep K 1 e := by
    rw [derivation_valuation_transfer_from_hypotheses]; exact sub_mem hSn (Submodule.mem_sup_right left_kernel_of_one_minus_eps)
  have hPc : (c ^ n)⁻¹ • (C (c ^ n) * P) = P := by
    rw [C_mul', smul_smul, inv_mul_cancel₀ (pow_ne_zero n hc), one_smul]
  rw [← hPc]
  exact Submodule.smul_mem _ _ hmem
end

end multivariate_polynomial_homogeneous.polynomial_system_degree_bounds
