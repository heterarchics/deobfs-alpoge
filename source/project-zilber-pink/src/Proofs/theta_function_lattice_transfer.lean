import Proofs.ultrametric_height_axioms
import Proofs.gaussian_sum_period_domain
import Proofs.complexified_matrix_symplectic

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.lie_algebra_height_and_submodule.I
open Matrix Complex matrix_quadratic_form_bounds matrix_quadratic_form_bounds.torus_fourier_theta_series
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {Ω : Matrix ι ι ℤ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ}

theorem proj (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) {f : (ι → ℂ) → ℂ} (hf : f ∈ theta_submodule Ω J) (h0 : f ≠ 0) {E : ℕ} (hE : 0 < E)
    (hp : ∀ m : ι → ℤ, L Ω (cast_vec_int_to_rat (((2 * E : ℕ) : ℤ) • m)) f = f) :
    ∃ (c : ℂ) (n : (ι → Fin (2 * E)) → ℤ) (y : (ι → Fin (2 * E)) → ι → ℤ), c ≠ 0 ∧
      c • Θ = ∑ μ, ex (n μ / (2 * (2 * E : ℕ))) • L Ω (((2 * E : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat (y μ)) f := by
  set e := 2 * E with he
  have : NeZero e := ⟨by omega⟩
  have he0 : (e : ℂ) ≠ 0 := NeZero.ne _
  set M : (ι → ℤ) → ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) := fun m => χ m • L Ω (cast_vec_int_to_rat m) with hM
  have m_le_m_sq : ∀ m m' h, M m (M m' h) = M (m + m') h := fun m m' h => by
    obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (integer_vector_in_lattice m) (integer_vector_in_lattice m')
    simp only [hM, LinearMap.smul_apply, map_smul, L_composition_law D.form, smul_smul, map_add]
    congr 1
    have : ex (n / 2) * ex (n / 2) = 1 := by rw [← exp_addition_formula, add_halves, exp_int_one]
    have h2 := D.field_additive_split m m'
    rw [hn] at h2 ⊢
    linear_combination ex (n / 2) * h2 + χ (m + m') * this
  let lift : (ι → ZMod e) → ι → ℤ := fun μ i => (μ i).val
  let conjugate_tau : (ι → ℤ) → ι → ZMod e := fun m i => m i
  have hlift : ∀ m μ, M m (M (lift μ) f) = M (lift (μ + conjugate_tau m)) f := fun m μ => by
    have : ∀ i, ∃ k : ℤ, (m + lift μ) i - lift (μ + conjugate_tau m) i = e * k := fun i => by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ e).1 ?_
      simp [lift, conjugate_tau, add_comm]
    choose k hk using this
    have h1 : m + lift μ = lift (μ + conjugate_tau m) + (e : ℤ) • k := by
      ext i; have := hk i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢; linarith
    have h2 : M ((e : ℤ) • k) f = f := by
      have : (e : ℤ) • k = (E : ℤ) • k + (E : ℤ) • k := by rw [← add_smul, he]; congr 1; push_cast; ring
      simp only [hM, LinearMap.smul_apply, hp]; rw [this, D.chi_double_is_one, one_smul]
    rw [m_le_m_sq, h1, ← m_le_m_sq, h2]
  let ψ : AddChar (ZMod e) ℂ := ZMod.stdAddChar
  let G : (ι → ZMod e) → (ι → ℂ) → ℂ := fun k => ∑ μ, ψ (k ⬝ᵥ μ) • M (lift μ) f
  have hG : ∃ k, G k ≠ 0 := by
    by_contra! hz
    have h1 : ∑ k, G k = 0 := by simp [hz]
    simp only [G] at h1
    rw [Finset.sum_comm, Finset.sum_eq_single 0] at h1
    · have : lift 0 = 0 := by ext; simp [lift]
      rw [← Finset.sum_smul] at h1
      simp [this, hM, D.chi_zero_equals_one, L_zero_is_identity, h0, NeZero.ne e] at h1
    · intro μ _ hμ
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hμ
      let Ψ : AddChar (ι → ZMod e) ℂ := ⟨fun k => ψ (k ⬝ᵥ μ), by simp, fun a b => by simp [AddChar.map_add_eq_mul]⟩
      have : ∑ k, Ψ k = 0 := AddChar.sum_eq_zero_iff_ne_zero.2 fun h => hi (by
        have : Ψ (Pi.single i 1) = 1 := by rw [h]; rfl
        refine ZMod.injective_stdAddChar ?_
        simpa [Ψ, ψ] using this)
      rw [← Finset.sum_smul]; exact smul_eq_zero_of_left this _
    · simp
  obtain ⟨k, hk⟩ := hG
  have m_le_g : ∀ m, ψ (k ⬝ᵥ conjugate_tau m) • M m (G k) = G k := fun m => by
    simp only [G, map_sum, map_smul, hlift, Finset.smul_sum, smul_smul]
    refine Fintype.sum_equiv (Equiv.addRight (conjugate_tau m)) _ _ fun μ => ?_
    simp [AddChar.map_add_eq_mul, mul_comm]
  set x : ι → ℂ := map_ofReal_formula (-Ω) *ᵥ ((e : ℂ)⁻¹ • cast_vec_int_to_rat (lift k)) with hx
  have hψ : ∀ m, ψ (k ⬝ᵥ conjugate_tau m) = ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) x) := fun m => by
    have : k ⬝ᵥ conjugate_tau m = ((lift k ⬝ᵥ m : ℤ) : ZMod e) := by simp [dotProduct, lift, conjugate_tau]
    rw [this, hx, D.form.dual_rep, ZMod.stdAddChar_coe, ex]
    congr 1
    simp only [dotProduct, int_vec_to_complex_entry, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, mul_div_assoc,
      Finset.sum_div]
    congr 2; ext i; field_simp
  have hGH : G k ∈ theta_submodule Ω J := Submodule.sum_mem _ fun μ _ =>
    Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (L_preserves_theta_submodule D.form hf _))
  obtain ⟨c, hc⟩ := D.uniq _ (L_preserves_theta_submodule D.form hGH x) fun m => by
    conv_rhs => rw [← m_le_g m]
    simp only [hM, LinearMap.smul_apply, map_smul, L_composition_law D.form, smul_smul, hψ]
    rw [add_comm x]; congr 1
    have : ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) x) * ex (alternating_bilinear_form_siegel_parabolic_covering Ω x (cast_vec_int_to_rat m) / 2) = ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) x / 2) := by
      rw [← exp_addition_formula]; congr 1; linear_combination (1 / 2) * D.form.special_perm_commutes_with_product x (cast_vec_int_to_rat m)
    linear_combination -this - ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) x) * ex (alternating_bilinear_form_siegel_parabolic_covering Ω x (cast_vec_int_to_rat m) / 2) * D.prop_to_sign m
  have hc0 : c ≠ 0 := fun h => L_injective x hk (by rw [hc, h, zero_smul])
  have : ∀ μ, ∃ (n : ℤ) (y : ι → ℤ), L Ω x (ψ (k ⬝ᵥ μ) • M (lift μ) f) =
      ex (n / (2 * e)) • L Ω ((e : ℂ)⁻¹ • cast_vec_int_to_rat y) f := fun μ => by
    obtain ⟨p, hp⟩ := sesquilinear_form_integer_valued Ω (integer_vector_in_lattice (lift μ)) (matrix_preserves_lattice_torus_fourier_theta_series (-Ω) (integer_vector_in_lattice (lift k)))
    obtain ⟨ε, hε⟩ : ∃ ε : ℤ, χ (lift μ) = ex (ε / 2) := (mul_self_eq_one_iff.1 (D.prop_to_sign _)).elim
      (fun h => ⟨0, by rw [h, Int.cast_zero, zero_div, torus_fourier_theta_series.complex_exponential_at_zero_equals_one]⟩) fun h => ⟨1, by
        rw [h, ← exp_pi_mul_I, ex]; congr 1; push_cast; ring⟩
    have h1 := hψ (lift μ)
    have h2 := D.form.special_perm_commutes_with_product x (cast_vec_int_to_rat (lift μ))
    rw [show alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat (lift μ)) x = (e : ℂ)⁻¹ * p by rw [hx, mulVec_smul, sesquilinear_form_smul_right, hp]] at h1 h2
    rw [show conjugate_tau (lift μ) = μ from funext fun i => by simp [conjugate_tau, lift]] at h1
    refine ⟨p + ε * e, (-Ω) *ᵥ lift k + (e : ℤ) • lift μ, ?_⟩
    rw [map_add, int_vec_to_complex_smul, Int.cast_natCast, smul_add, inv_smul_smul₀ he0, ← int_matrix_vec_mul_compat_complex, ← mulVec_smul, ← hx]
    simp only [hM, LinearMap.smul_apply, map_smul, L_composition_law D.form, smul_smul, h1, hε, ← exp_addition_formula,
      eq_neg_of_add_eq_zero_left h2]
    congr 2
    push_cast
    field_simp
    ring
  choose n y hy using this
  let q : (ι → Fin e) ≃ (ι → ZMod e) := Equiv.piCongrRight fun _ => (ZMod.finEquiv e).toEquiv
  exact ⟨c, n ∘ q, y ∘ q, hc0, by
    rw [← hc, map_sum, Finset.sum_congr rfl fun μ _ => hy μ, ← q.sum_comp]; rfl⟩

theorem lift_map_ring_equiv_compat (D₁ : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D₂ : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type) {A : Matrix ι ι ℤ} {D : ℕ} (hD : 0 < D)
    (hA : Aᵀ * Ω * A = ((D : ℤ) ^ 2) • Ω) (left_kernel_of_one_minus_eps : over_morphism_component_properties A * J = J' * over_morphism_component_properties A) : ∃ s : ℂ, s ≠ 0 ∧ ∀ M : ℕ, 0 < M → ∀ c : ι → ℤ,
    ∃ (n : (ι → Fin (2 * D)) → ℤ) (x : (ι → Fin (2 * D)) → ι → ℤ), ∀ y,
      s * L Ω ((M : ℂ)⁻¹ • cast_vec_int_to_rat c) tiling_type ((D : ℂ)⁻¹ • map_ofReal_formula A *ᵥ y) = ∑ m, ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)) *
        L Ω (((2 * D ^ 2 * M : ℕ) : ℂ)⁻¹ • cast_vec_int_to_rat (x m)) Θ y := by
  have hF := D₁.form
  have h0 : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have ha := scaled_matrix_preserves_complex_bilinear_form hD hA
  obtain ⟨i_two_ge_one, inv_gamma_mul_eq_one⟩ := symplectic_inverse_bound hF ha
  have a_sq_le_j : ((D : ℂ)⁻¹ • map_ofReal_formula A) * torus_fourier_theta_series.real_cast_bound_at_level J = torus_fourier_theta_series.real_cast_bound_at_level J' * ((D : ℂ)⁻¹ • map_ofReal_formula A) := by
    rw [smul_mul_assoc, mul_smul_comm, ← ofReal_conj_compatibility, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]
  simp only [← smul_mulVec]
  rw [show -(map_ofReal_formula Ω * ((D : ℂ)⁻¹ • map_ofReal_formula A)ᵀ * map_ofReal_formula Ω) = (D : ℂ)⁻¹ • map_ofReal_formula (-(Ω * Aᵀ * Ω)) by simp [int_to_complex_matrix_transpose]] at i_two_ge_one inv_gamma_mul_eq_one
  generalize (D : ℂ)⁻¹ • map_ofReal_formula A = a, -(Ω * Aᵀ * Ω) = B at *
  have hz : ∀ m, ((D : ℂ)⁻¹ • map_ofReal_formula B) *ᵥ cast_vec_int_to_rat m = (D : ℂ)⁻¹ • cast_vec_int_to_rat (B *ᵥ m) := fun m => by rw [smul_mulVec, int_matrix_vec_mul_compat_complex]
  generalize (D : ℂ)⁻¹ • map_ofReal_formula B = b at *
  have hb : bᵀ * map_ofReal_formula Ω * b = map_ofReal_formula Ω := by
    conv_lhs => rw [← ha, ← mul_assoc, ← mul_assoc, ← transpose_mul, mul_assoc, inv_gamma_mul_eq_one]
    simp
  obtain ⟨s, n, x, s0, e⟩ := proj D₂ (pullback_preserves_function_class_torus_fourier_theta_series hb (by
    linear_combination (norm := noncomm_ring) i_two_ge_one * (torus_fourier_theta_series.real_cast_bound_at_level J * b) - b * a_sq_le_j * b - b * torus_fourier_theta_series.real_cast_bound_at_level J' * inv_gamma_mul_eq_one) D₁.jet_implies)
    (fun h => D₁.ne (funext fun y => by simpa [i_two_ge_one] using congrFun h (a *ᵥ y))) hD fun m => funext fun y => by
      rw [operator_composition_under_linear_map hb, hz, mulVec_smul, int_vec_to_complex_smul, smul_smul, show (D : ℂ)⁻¹ * ((2 * D : ℕ) : ℤ) = 2 by
        push_cast; field_simp, two_smul, ← map_add, D₁.law, D₁.chi_double_is_one, one_smul]
  refine ⟨s, s0, fun M hM c => ?_⟩
  have M0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  choose p hp using fun m => sesquilinear_form_integer_valued Ω (integer_vector_in_lattice c) (integer_vector_in_lattice (x m))
  refine ⟨fun m => 2 * D ^ 3 * M * (n m * M + p m), fun m => B *ᵥ ((2 * D : ℤ) • c + (M : ℤ) • x m), fun y => ?_⟩
  have := congrFun (congrArg (L Ω ((M : ℂ)⁻¹ • cast_vec_int_to_rat c)) e) (a *ᵥ y)
  simp only [map_smul, map_sum, L_composition_law hF, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, operator_composition_under_linear_map hb, mulVec_mulVec, i_two_ge_one,
    one_mulVec, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right, hp, ← mul_assoc, ← exp_addition_formula, mulVec_add, mulVec_smul, hz] at this
  refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
  congr 3
  · push_cast
    field_simp
  · simp only [mulVec_add, mulVec_smul, map_add, int_vec_to_complex_smul, smul_add, smul_smul]
    push_cast
    congr 3 <;> field_simp

theorem block_matrix_mulVec_pair {R : Type} [CommRing R] (A : Matrix ι ι R) (x : ι × κ → R) (i j) :
    (extract_witness_from_existential_bounded_field_degree_framework κ A *ᵥ x) (i, j) = (A *ᵥ fun i => x (i, j)) i := by
  simp [extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

theorem block_matrix_bilinear_form_decomp (x y : ι × κ → ℂ) : alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework κ Ω) x y = ∑ j, alternating_bilinear_form_siegel_parabolic_covering Ω (fun i => x (i, j)) fun i => y (i, j) := by
  rw [alternating_bilinear_form_siegel_parabolic_covering, show map_ofReal_formula (extract_witness_from_existential_bounded_field_degree_framework κ Ω) = extract_witness_from_existential_bounded_field_degree_framework κ (map_ofReal_formula Ω) from blockDiagonal_map _ _ (map_zero _), dotProduct,
    Fintype.sum_prod_type_right]
  simp only [block_matrix_mulVec_pair]
  rfl

theorem ex_norm_bounded (c : ℂ) (x y : ι × κ → ℂ) :
    ex (c * alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework κ Ω) x y) = ∏ j, ex (c * alternating_bilinear_form_siegel_parabolic_covering Ω (fun i => x (i, j)) fun i => y (i, j)) := by
  simp only [ex, block_matrix_bilinear_form_decomp, Finset.mul_sum, exp_sum]

theorem block_matrix_theta_product (x y : ι × κ → ℂ) : L (extract_witness_from_existential_bounded_field_degree_framework κ Ω) x (fun y => ∏ j, Θ fun i => y (i, j)) y =
    ∏ j, L Ω (fun i => x (i, j)) Θ fun i => y (i, j) := by
  simp only [torus_fourier_theta_series.L_apply_x, div_eq_inv_mul, ← neg_mul_comm, ex_norm_bounded, Finset.prod_mul_distrib]
  rfl

theorem pow (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) : theta_structure_torus_fourier_theta_series (extract_witness_from_existential_bounded_field_degree_framework κ Ω) (fun m => ∏ j, χ fun i => m (i, j)) (extract_witness_from_existential_bounded_field_degree_framework κ J)
    fun y => ∏ j, Θ fun i => y (i, j) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  have sq : ∀ {R : Type} [CommRing R] {A : Matrix ι ι R}, A * A = -1 → extract_witness_from_existential_bounded_field_degree_framework κ A * extract_witness_from_existential_bounded_field_degree_framework κ A = -1 := fun h => by
    rw [extract_witness_from_existential_bounded_field_degree_framework, ← blockDiagonal_mul, h, ← blockDiagonal_one, ← blockDiagonal_neg]; rfl
  have span_covers_top : ∀ v : ι × κ → ℂ, torus_fourier_theta_series.real_cast_bound_at_level (extract_witness_from_existential_bounded_field_degree_framework κ J) *ᵥ v = I • v ↔ ∀ j, (torus_fourier_theta_series.real_cast_bound_at_level J *ᵥ fun i => v (i, j)) = I • fun i => v (i, j) :=
    fun v => by
      rw [show torus_fourier_theta_series.real_cast_bound_at_level (extract_witness_from_existential_bounded_field_degree_framework κ J) = extract_witness_from_existential_bounded_field_degree_framework κ (torus_fourier_theta_series.real_cast_bound_at_level J) from blockDiagonal_map _ _ (map_zero _), funext_iff, Prod.forall,
        forall_comm]
      simp only [block_matrix_mulVec_pair, funext_iff, Pi.smul_apply]
  refine ⟨⟨by rw [extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose, ← blockDiagonal_neg, D.form.ad_L_anticommutes_with]; rfl, sq D.form.sq⟩, sq D.sq, ?_,
    fun m => by simp only [← Finset.prod_mul_distrib, D.prop_to_sign, Finset.prod_const_one], ⟨?_, fun v boolean_component_weight y => ?_⟩,
    fun m => funext fun y => ?_, Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩,
    fun f hf hl => ?_⟩
  · rw [show over_morphism_component_properties (extract_witness_from_existential_bounded_field_degree_framework κ Ω) = extract_witness_from_existential_bounded_field_degree_framework κ (over_morphism_component_properties Ω) from blockDiagonal_map _ _ (map_zero _), extract_witness_from_existential_bounded_field_degree_framework, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_add, ← blockDiagonal_zero]
    exact congrArg _ (funext fun _ => D.sp)
  · have := fun j : κ => D.jet_implies.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0
    simp only [add_zero] at this
    exact ⟨continuous_finsetProd _ fun j _ => (this j).1, fun p q =>
      Differentiable.fun_finsetProd fun j _ => (this j).2 p q⟩
  · simp only [div_eq_inv_mul, ← neg_mul_comm, ex_norm_bounded, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => (D.jet_implies.2 _ ((span_covers_top v).1 boolean_component_weight j) fun i => y (i, j)).trans (by
      rw [neg_div, div_eq_inv_mul, ← neg_mul])
  · rw [block_matrix_theta_product, Pi.smul_apply, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law fun i => m (i, j)) _
  have h1 : ∀ j (z : ι × κ → ℂ), ∃ c : ℂ, (fun y => f fun p => if p.2 = j then y p.1 else z p) = c • Θ := fun j z => by
    have o : ∀ v y : ι → ℂ, alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework κ Ω) (fun p => if p.2 = j then v p.1 else 0)
        (fun p => if p.2 = j then y p.1 else z p) = alternating_bilinear_form_siegel_parabolic_covering Ω v y := fun v y => by
      rw [block_matrix_bilinear_form_decomp, Finset.sum_eq_single j (fun l _ h => by simp only [if_neg h]; exact sesquilinear_form_zero_left _ _) (by simp)]
      simp
    have a : ∀ v y : ι → ℂ, (fun p : ι × κ => if p.2 = j then (y + v) p.1 else z p) =
        (fun p => if p.2 = j then y p.1 else z p) + fun p => if p.2 = j then v p.1 else 0 := fun v y =>
      funext fun p => by simp only [Pi.add_apply]; split_ifs <;> simp
    refine D.uniq _ ⟨?_, fun v boolean_component_weight y => ?_⟩ fun m => eigenvalue_shift_characterization.2 fun y => ?_
    · convert hf.1.comp (LinearMap.pi fun p : ι × κ => if p.2 = j then LinearMap.proj p.1 else 0)
        (fun p => if p.2 = j then 0 else z p) using 3
      ext p
      simp only [Pi.add_apply, LinearMap.pi_apply]
      split_ifs <;> simp
    · simp only [a, ← o]
      refine hf.2 _ ((span_covers_top _).2 fun l => ?_) _
      by_cases h : l = j
      · simpa only [if_pos h] using boolean_component_weight
      · simp only [if_neg h]
        exact (mulVec_zero _).trans (smul_zero _).symm
    · have := eigenvalue_shift_characterization.1 (hl fun p => if p.2 = j then m p.1 else 0) fun p => if p.2 = j then y p.1 else z p
      rw [show cast_vec_int_to_rat (fun p : ι × κ => if p.2 = j then m p.1 else 0) = fun p => if p.2 = j then cast_vec_int_to_rat m p.1 else 0 from
        funext fun p => by simp [int_vec_to_complex_entry], o, ← a, Finset.prod_eq_single j (fun l _ h => by
          simp only [if_neg h]; exact D.chi_zero_equals_one) (by simp)] at this
      simpa only [if_true] using this
  have h2 : ∀ (s : Finset κ) z, f z * Θ y₀ ^ s.card =
      (∏ j ∈ s, Θ fun i => z (i, j)) * f fun p => if p.2 ∈ s then y₀ p.1 else z p := fun s z => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      obtain ⟨c, hc⟩ := h1 j fun p => if p.2 ∈ s then y₀ p.1 else z p
      have e1 : (f fun p => if p.2 ∈ s then y₀ p.1 else z p) = c * Θ fun i => z (i, j) :=
        (congrArg f (funext fun p => by
          by_cases h : p.2 = j
          · subst h; simp [hj]
          · simp [h])).trans (congrFun hc _)
      have e2 : (f fun p => if p.2 ∈ insert j s then y₀ p.1 else z p) = c * Θ y₀ :=
        (congrArg f (funext fun p => by by_cases h : p.2 = j <;> simp [h])).trans (congrFun hc _)
      rw [Finset.card_insert_of_notMem hj, Finset.prod_insert hj, pow_succ, ← mul_assoc, ih, e1, e2]
      ring
  exact ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card κ, funext fun z => by
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy), mul_comm _ (∏ _, _)]
    simpa using h2 Finset.univ z⟩

theorem trace_via_single_entries {g : ℕ} (τ : triplet_structure g) (N : ℕ) (a : fin_g_coproduct g → ℤ) (y : fin_g_coproduct g → ℝ) :
    bilinear_form_shift_operator.structure_morphism_data (-Matrix.J (Fin g) ℤ) (bilinear_form_shift_operator.apply_group_element_at_index N a) (gaussian_sum_period_domain.theta_series_sum_theta_series_lie_algebra τ) y =
      L (Matrix.J (Fin g) ℤ) ((N : ℂ)⁻¹ • cast_vec_int_to_rat a) (base_scale_factor τ) (construct_H_from_e y) := by
  rw [bilinear_form_shift_operator.structure_morphism_data, torus_fourier_theta_series.L_apply_x, gaussian_sum_period_domain.eq_complex_dot, show (N : ℂ)⁻¹ • cast_vec_int_to_rat a = construct_H_from_e (bilinear_form_shift_operator.apply_group_element_at_index N a) from funext fun i => by
    simp [construct_H_from_e, bilinear_form_shift_operator.apply_group_element_at_index, int_vec_to_complex_entry, div_eq_inv_mul], show construct_H_from_e (y + bilinear_form_shift_operator.apply_group_element_at_index N a) = construct_H_from_e y + construct_H_from_e (bilinear_form_shift_operator.apply_group_element_at_index N a) from
      funext fun i => ofReal_add _ _, bilinear_form_shift_operator.exp_decay_factor, ex]
  generalize Matrix.J (Fin g) ℤ = E
  congr 3
  simp [bilinear_form_shift_operator.alternating_bilinear_form_siegel_parabolic_covering, alternating_bilinear_form_siegel_parabolic_covering, dotProduct, mulVec, construct_H_from_e, int_matrix_to_complex_entry, -Fintype.sum_sum_type]

theorem real_to_complex_scaled_mulVec (A : Matrix ι ι ℤ) (D : ℕ) (y : ι → ℝ) :
    construct_H_from_e ((D : ℝ)⁻¹ • bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat A) *ᵥ y) = (D : ℂ)⁻¹ • map_ofReal_formula A *ᵥ construct_H_from_e y := funext fun i => by
  simp [construct_H_from_e, bilinear_form_shift_operator.map_to_real_x, bilinear_form_shift_operator.map_int_to_rat, mulVec, dotProduct, int_matrix_to_complex_entry]

theorem period_domain_implies_product_expansion (l1 : inverse_sq_list) : universal_product_expansion_holds := by
  have q : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ), bilinear_form_shift_operator.map_to_real_x (bilinear_form_shift_operator.map_int_to_rat A) = over_morphism_component_properties A := fun A =>
    Matrix.ext fun i j => Rat.cast_intCast _
  refine ⟨fun g A D hD hA τ hτ τ' hτ' left_kernel_of_one_minus_eps => ?_, fun g τ hτ κ _ _ A D ⟨hD, hA, left_kernel_of_one_minus_eps⟩ => ?_⟩
  · obtain ⟨s, s0, H⟩ := lift_map_ring_equiv_compat (lattice_polarization_property l1 hτ) (lattice_polarization_property l1 hτ') hD hA (q A ▸ left_kernel_of_one_minus_eps)
    obtain ⟨n, x, e⟩ := H 1 one_pos 0
    refine ⟨s, n, x, s0, fun y => ?_⟩
    have := e (construct_H_from_e y)
    rw [map_zero, smul_zero, L_zero_is_identity, ← real_to_complex_scaled_mulVec, ← gaussian_sum_period_domain.eq_complex_dot, mul_one] at this
    refine this.trans (Finset.sum_congr rfl fun m _ => ?_)
    rw [trace_via_single_entries, theta_series_lie_algebra.exp_decay_factor, ex]
    congr 4
    push_cast
    ring
  · have n : ∀ {R : Type} [CommRing R] (X : matrix_over g R), extract_witness_from_existential_bounded_field_degree_framework κ (-X) = -extract_witness_from_existential_bounded_field_degree_framework κ X := fun X => blockDiagonal_neg fun _ => X
    replace left_kernel_of_one_minus_eps : extract_witness_from_existential_bounded_field_degree_framework κ (-cast_to_complex τ) * _ = _ * extract_witness_from_existential_bounded_field_degree_framework κ (-cast_to_complex τ) := left_kernel_of_one_minus_eps
    rw [n, mul_neg, neg_mul, smul_neg, neg_inj] at hA
    rw [n, mul_neg, neg_mul, neg_inj, q] at left_kernel_of_one_minus_eps
    obtain ⟨s, s0, H⟩ := lift_map_ring_equiv_compat (pow (lattice_polarization_property l1 hτ)) (pow (lattice_polarization_property l1 hτ)) hD hA left_kernel_of_one_minus_eps.symm
    refine ⟨s, s0, fun M hM c => ?_⟩
    obtain ⟨n, x, e⟩ := H M hM c
    refine ⟨fun m => ex (n m / (2 * (2 * D ^ 2 * M) ^ 2 : ℕ)), x, fun m => by
      rw [← zpow_natCast, ← exp_mul_int, Int.cast_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (by positivity)),
        exp_int_one], fun y => ?_⟩
    have := e (construct_H_from_e y)
    simp only [← real_to_complex_scaled_mulVec, block_matrix_theta_product] at this
    simp only [trace_via_single_entries]
    exact this

end theta_series_lie_algebra.lie_algebra_height_and_submodule.I
