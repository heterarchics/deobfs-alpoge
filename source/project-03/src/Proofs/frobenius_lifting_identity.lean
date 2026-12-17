module

public import Proofs.frobenius_det_vanishing

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting

open Matrix

theorem main_conjunction_implies_char_p_identity_descent_data_frobenius_lifting_3 : main_conjunction_implies_char_p_identity_descent_data_frobenius_lifting_2 := by
  intro left_kernel_of_one_minus_eps hT hL hI p _ g n n' r ι B S R K B' S' R' K' J L σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    𝒟 h_base_changed_data φ μ μ' u v f W F δ chosen_elem ϖ δ' h_param_14 β γ hr hc hδ hF h_delta_prime_bound h_aux
  set w := φ.map_coeff_addHom (𝒟.base W) ^ p with hw
  let Φ : h_base_changed_data.triple_from_pair →ₗ[R'] L → R' := LinearMap.pi fun l => μ'.form l
  have hΦ : ∀ ω, μ'.eval_variable_type (RingHom.id R') ω = Φ ω := fun _ => rfl
  have complex_sign_to_zmod2 : ∀ ω, μ.eval_variable_type φ.map_coeff_addHom ω = v • Φ (φ.push ω) := by
    intro ω; ext l; simp [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.eval_variable_type, hc.2, Φ]
  have hdiff : ∀ j, μ.eval_variable_type φ.map_coeff_addHom (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func j)) =
      (v * u) • μ'.eval_variable_type (RingHom.id R') (h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules (μ'.func j)) := by
    intro j
    have hz : (⟨φ.onFun (μ.func j), φ.morphism_preserves_pole_submodule (μ.func j).2⟩ : h_base_changed_data.degree_submodule n) =
        u • μ'.func j := Subtype.ext (hc.1 j)
    rw [complex_sign_to_zmod2, φ.push_of_embed, hz, map_smul, map_smul, hΦ, smul_smul]
  have h_frobenius_defect_eq : ∀ b, w * δ' b = φ.map_coeff_addHom (F.frobenius_defect p 𝒟.base δ b) +
      ∑ i, δ' (f i) * φ.map_coeff_addHom (F.frobenius_part_power p 𝒟.base i b) := fun b => by
    simpa using (left_kernel_of_one_minus_eps p B R σ f W F 𝒟.base δ hδ).2.2.2.2 R' φ.map_coeff_addHom 1 δ' h_delta_prime_bound b
  have hT' := hT p g n n' ι B S R K B' S' R' K' (Option σ) 𝒟 h_base_changed_data φ
    (fun i => i.elim (𝒟.base W ^ p) fun _ => 0)
    (fun i => i.elim (F.frobenius_defect p 𝒟.base δ) (F.frobenius_part_power p 𝒟.base))
    (fun i => i.elim chosen_elem ϖ) 1 δ' h_param_14 (fun i => i.elim 1 fun s => δ' (f s)) w
    (fun i => by cases i; exacts [hF.1, hF.2 _]) h_aux (by simp [Fintype.sum_option, hw])
    (fun b => by simp [Fintype.sum_option, h_frobenius_defect_eq b])
  set U : Fin g → L → R' := fun a => Φ (φ.push (chosen_elem a)) + ∑ s, δ' (f s) • Φ (φ.push (ϖ s a))
  set N : Matrix (Fin g) (Fin g) R' := Matrix.of fun c a => w * φ.matrix c a ^ p
  have hmem : ∀ a, U a - (fun a => ∑ c, N c a • μ'.eval_variable_type (RingHom.id R') (h_param_14 c)) a ∈
      Submodule.span R' (Set.range fun z => μ'.eval_variable_type (RingHom.id R') (h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules z)) := by
    intro a
    obtain ⟨z, hz⟩ := hT' a
    have h1 : ∑ c, N c a • Φ (h_param_14 c) = U a + Φ (h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules z) := by
      simpa [N, U, Fintype.sum_option, map_sum, map_smul, mul_smul, Finset.smul_sum]
        using congrArg Φ hz
    simp only [hΦ, h1, sub_add_cancel_left]
    exact Submodule.neg_mem _ (Submodule.subset_span ⟨z, rfl⟩)
  have hcol : MvPolynomial.eval₂ φ.map_coeff_addHom (fun i => δ' (f i)) (μ.polynomial β γ chosen_elem ϖ) =
      v ^ g * (v * u) ^ r * μ'.submatrix_deletion (RingHom.id R') β γ U := by
    have hM : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim
        (fun a => μ.eval_variable_type φ.map_coeff_addHom (chosen_elem a) + ∑ s, δ' (f s) • μ.eval_variable_type φ.map_coeff_addHom (ϖ s a))
        (fun b => μ.eval_variable_type φ.map_coeff_addHom (𝒟.derivation_map_descent_data_morphisms_pole_submodules (μ.func (β b)))) j (γ i)) =
        Matrix.of fun i j => Sum.elim (fun _ => v) (fun _ => v * u) j *
          Matrix.of (fun i j : Fin g ⊕ Fin r => Sum.elim U
            (fun b => μ'.eval_variable_type (RingHom.id R') (h_base_changed_data.derivation_map_descent_data_morphisms_pole_submodules (μ'.func (β b)))) j (γ i))
            i j := by
      ext i (a | b)
      · simp [U, complex_sign_to_zmod2, Finset.mul_sum, mul_add, mul_left_comm]
      · simp [hdiff]
    rw [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.polynomial_eval_compat, geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion, hM, det_mul_row,
      Fintype.prod_sum_type]
    simp [geometric_setup_linear_recurrence_and_polynomial_bounds.dual_basis_data_structure_descent_data_morphisms_pole_submodules.submatrix_deletion]
  have det_bound_divisibility : N.det = w ^ g * φ.matrix.det ^ p := by
    have : N = w • (frobenius R' p).mapMatrix φ.matrix := by ext c a; simp [N, frobenius_def]
    rw [this, det_smul, Fintype.card_fin, ← RingHom.map_det, frobenius_def]
  rw [hcol, hI g n n' r ι B' S' R' K' J L R' h_base_changed_data μ' (RingHom.id R') β γ U _ hr hmem, hL, det_bound_divisibility, hw,
    ← pow_mul]
  ring

end bounded_height_framework.gaussian_theta_transformations.descent_data_frobenius_lifting
