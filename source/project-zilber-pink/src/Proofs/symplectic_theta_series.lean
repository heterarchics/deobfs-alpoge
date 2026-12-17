import Proofs.matrix_integer_cast
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ} {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}

theorem symplectic_character_identity (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω) : ∃ e : ι → ℤ,
    ((∀ m, χ (γ *ᵥ m) = χ m) → e = 0) ∧ ∀ m, χ (γ *ᵥ m) * χ m = ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) ((2 : ℂ)⁻¹ • cast_vec_int_to_rat e)) := by
  classical
  have n0 : ∀ m, χ m ≠ 0 := fun m => left_ne_zero_of_mul_eq_one (D.prop_to_sign m)
  let a : ι → ℤ := fun i => if χ (γ *ᵥ Pi.single i 1) * χ (Pi.single i 1) = 1 then 0 else 1
  refine ⟨(-Ω) *ᵥ a, fun h => ?_, fun m => ?_⟩
  · rw [show a = 0 from funext fun i => if_pos (by rw [h, D.prop_to_sign]), mulVec_zero]
  rw [← int_matrix_vec_mul_compat_complex, ← mulVec_smul, D.form.dual_rep]
  refine homomorphism_is_exponential_dot_product (φ := fun m => χ (γ *ᵥ m) * χ m) (fun m => mul_ne_zero (n0 _) (n0 _)) (fun x z => ?_) (fun i => ?_) m
  · obtain ⟨n, hn⟩ := sesquilinear_form_integer_valued Ω (integer_vector_in_lattice x) (integer_vector_in_lattice z)
    have h1 := D.field_additive_split (γ *ᵥ x) (γ *ᵥ z)
    rw [← int_matrix_vec_mul_compat_complex, ← int_matrix_vec_mul_compat_complex, sesquilinear_form_matrix_transform, ← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ, ← alternating_bilinear_form_siegel_parabolic_covering, ← mulVec_add] at h1
    rw [mul_mul_mul_comm, h1, D.field_additive_split x z, mul_mul_mul_comm, ← exp_addition_formula, add_halves, hn, exp_int_one, one_mul]
  · simp only [a, Pi.smul_apply, int_vec_to_complex_entry]
    split_ifs with h
    · simp [h, complex_exponential_at_zero_equals_one, -mulVec_single]
    · rw [(mul_self_eq_one_iff.1 (by rw [mul_mul_mul_comm, D.prop_to_sign, D.prop_to_sign, one_mul])).resolve_left h, ex, ← exp_pi_mul_I]
      congr 1; simp; ring
theorem symplectic_function_proportionality (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series Ω χ J' tiling_type) {γ : Matrix ι ι ℤ} (hγ : γᵀ * Ω * γ = Ω)
    (left_kernel_of_one_minus_eps : over_morphism_component_properties γ * J = J' * over_morphism_component_properties γ) {x : ι → ℂ} (hx : ∀ m, χ (γ *ᵥ m) * χ m = ex (alternating_bilinear_form_siegel_parabolic_covering Ω (cast_vec_int_to_rat m) x)) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, tiling_type (map_ofReal_formula γ *ᵥ y) = c * L Ω x Θ y := by
  have F := D.form
  have ha : (map_ofReal_formula γ)ᵀ * map_ofReal_formula Ω * map_ofReal_formula γ = map_ofReal_formula Ω := by rw [← int_to_complex_matrix_transpose, ← map_mul, ← map_mul, hγ]
  have hl : ∀ m, L Ω (cast_vec_int_to_rat m) (fun y => tiling_type (map_ofReal_formula γ *ᵥ y)) = χ (γ *ᵥ m) • fun y => tiling_type (map_ofReal_formula γ *ᵥ y) := fun m =>
    funext fun y => by rw [operator_composition_under_linear_map ha, int_matrix_vec_mul_compat_complex, D'.law]; rfl
  obtain ⟨c, hc⟩ := D.uniq _ (L_preserves_theta_submodule F (pullback_preserves_function_class_torus_fourier_theta_series ha (by rw [← ofReal_conj_compatibility, ← map_mul, ← map_mul, left_kernel_of_one_minus_eps]) D'.jet_implies) (-x)) fun m => by
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.prop_to_sign (γ *ᵥ m))) ?_
    refine smul_right_injective _ (left_ne_zero_of_mul_eq_one (D.prop_to_sign m)) ?_
    change _ • _ • _ = _ • _ • _
    rw [smul_comm (χ (γ *ᵥ m)) (χ m), ← map_smul (L Ω (-x)), ← hl, L_composition_law F, L_composition_law F, add_comm (-x)]
    simp only [smul_smul, ← mul_assoc, D.prop_to_sign, one_mul]
    rw [mul_comm (χ m), hx, ← exp_addition_formula, ← neg_one_smul ℂ x, sesquilinear_form_smul_left_torus_fourier_theta_series, sesquilinear_form_smul_right]
    congr 2; linear_combination (1 / 2) * F.special_perm_commutes_with_product x (cast_vec_int_to_rat m)
  have e := congrArg (L Ω x) hc
  rw [L_composition_law F, add_neg_cancel, L_zero_is_identity, ← neg_one_smul ℂ x, sesquilinear_form_smul_right, F.self, mul_zero, zero_div, complex_exponential_at_zero_equals_one, one_smul, map_smul] at e
  refine ⟨c, fun h => D'.ne (funext fun y => ?_), congrFun e⟩
  simpa [h, (symplectic_inverse_bound F ha).2, -mul_neg] using congrFun e ((-(map_ofReal_formula Ω * (map_ofReal_formula γ)ᵀ * map_ofReal_formula Ω)) *ᵥ y)
omit [DecidableEq ρ] in
theorem approximation_condition_torus_fourier_theta_series.pull {ρ' : Type} [Fintype ρ'] (l : approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ v v' s s' B C) (μ : Matrix ρ ρ' ℤ) :
    approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ (v * lifting_with_ring_hom μ) (v' * lifting_with_ring_hom μ) ((lifting_with_ring_hom μ)ᵀ * s * lifting_with_ring_hom μ) ((lifting_with_ring_hom μ)ᵀ * s' * lifting_with_ring_hom μ) (fun K => B K * μ)
      fun K => μᵀ * C K * μ := fun N K a b m hm => by
  have d : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ ((lifting_with_ring_hom μ)ᵀ * X * lifting_with_ring_hom μ) *ᵥ m = (lifting_with_ring_hom μ *ᵥ m) ⬝ᵥ X *ᵥ lifting_with_ring_hom μ *ᵥ m := fun X => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose]
  simp only [map_mul_int_to_complex, map_transpose_int_to_complex, ← Matrix.sub_mul, ← Matrix.mul_sub, d]
  simpa only [← mulVec_mulVec] using l N K a b _ (scalar_mul_preserves_lattice_membership μ hm)

def definable_x {ι ρ R : Type} (y : ι × ρ → R) (j : ρ) (i : ι) : R := y (i, j)
def embed_single_slice {ι R : Type} [Zero R] (j : ρ) (x : ι → R) (p : ι × ρ) : R := if p.2 = j then x p.1 else 0
def extract_witness_from_existential_bounded_field_degree_framework {ι R : Type} [Zero R] (ρ : Type) [DecidableEq ρ] (X : Matrix ι ι R) : Matrix (ι × ρ) (ι × ρ) R :=
  blockDiagonal fun _ => X
def nat_poly_bound_growth_bound_predicates {ι : Type} (ρ : Type) [Fintype ρ] (Θ : (ι → ℂ) → ℂ) (y : ι × ρ → ℂ) : ℂ := ∏ j, Θ (definable_x y j)
omit [DecidableEq ι] in
theorem block_matrix_mulVec_pair {R : Type} [CommRing R] (X : Matrix ι ι R) (y : ι × ρ → R) (j : ρ) : definable_x (extract_witness_from_existential_bounded_field_degree_framework ρ X *ᵥ y) j = X *ᵥ definable_x y j := by
  ext i; simp [definable_x, extract_witness_from_existential_bounded_field_degree_framework, mulVec, dotProduct, blockDiagonal_apply, Fintype.sum_prod_type]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem block_diagonal_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (X : Matrix ι ι R) :
    (extract_witness_from_existential_bounded_field_degree_framework ρ X).map f = extract_witness_from_existential_bounded_field_degree_framework ρ (X.map f) := blockDiagonal_map _ _ (map_zero f)
theorem block_diag_commutes_with_adj (X : Matrix ι ι ℤ) : map_ofReal_formula (extract_witness_from_existential_bounded_field_degree_framework ρ X) = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula X) := block_diagonal_map (Int.castRingHom ℂ) X
theorem block_diag_commutes_with_conj_transpose (X : Matrix ι ι ℤ) : over_morphism_component_properties (extract_witness_from_existential_bounded_field_degree_framework ρ X) = extract_witness_from_existential_bounded_field_degree_framework ρ (over_morphism_component_properties X) := block_diagonal_map (Int.castRingHom ℝ) X
theorem block_diag_commutes_with_transpose (X : Matrix ι ι ℝ) : real_cast_bound_at_level (extract_witness_from_existential_bounded_field_degree_framework ρ X) = extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level X) := block_diagonal_map ofRealHom X
omit [DecidableEq ι] in
theorem mul_closed_in {R : Type} [CommRing R] (X Y : Matrix ι ι R) : extract_witness_from_existential_bounded_field_degree_framework ρ X * extract_witness_from_existential_bounded_field_degree_framework ρ Y = extract_witness_from_existential_bounded_field_degree_framework ρ (X * Y) := (blockDiagonal_mul _ _).symm
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem map_transpose {R : Type} [CommRing R] (X : Matrix ι ι R) : (extract_witness_from_existential_bounded_field_degree_framework ρ X)ᵀ = extract_witness_from_existential_bounded_field_degree_framework ρ Xᵀ := blockDiagonal_transpose _
omit [Fintype ι] [Fintype ρ] in
theorem map_neg_one_x {R : Type} [CommRing R] : extract_witness_from_existential_bounded_field_degree_framework ρ (-1 : Matrix ι ι R) = -1 :=
  (blockDiagonal_neg _).trans (congrArg _ blockDiagonal_one)
theorem block_matrix_bilinear_form_decomp (x y : ι × ρ → ℂ) : alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) x y = ∑ j, alternating_bilinear_form_siegel_parabolic_covering Ω (definable_x x j) (definable_x y j) := by
  simp only [alternating_bilinear_form_siegel_parabolic_covering, block_diag_commutes_with_adj, ← block_matrix_mulVec_pair]
  simp [dotProduct, Fintype.sum_prod_type_right, definable_x]
theorem ex_sum_to_prod {α : Type} (t : Finset α) (f : α → ℂ) : ex (∑ j ∈ t, f j) = ∏ j ∈ t, ex (f j) := by
  simp [ex, Finset.mul_sum, exp_sum]
theorem linear_form_decomposition (f : (ι → ℂ) → ℂ) (x y : ι × ρ → ℂ) : L (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) x (nat_poly_bound_growth_bound_predicates ρ f) y = ∏ j, L Ω (definable_x x j) f (definable_x y j) := by
  simp only [L_apply_x, Finset.prod_mul_distrib, ← ex_sum_to_prod, block_matrix_bilinear_form_decomp, ← Finset.sum_div, Finset.sum_neg_distrib]; rfl
omit [Fintype ρ] in
theorem single_component_extract {ι R : Type} [Zero R] (j j' : ρ) (x : ι → R) : definable_x (embed_single_slice j x) j' = if j' = j then x else 0 := by
  ext i; simp only [definable_x, embed_single_slice]; split_ifs <;> rfl
theorem bilinear_form_single_site (j : ρ) (x : ι → ℂ) (y : ι × ρ → ℂ) : alternating_bilinear_form_siegel_parabolic_covering (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) (embed_single_slice j x) y = alternating_bilinear_form_siegel_parabolic_covering Ω x (definable_x y j) := by
  rw [block_matrix_bilinear_form_decomp, Finset.sum_eq_single j (fun b _ h => by rw [single_component_extract, if_neg h, sesquilinear_form_zero_left]) (by simp), single_component_extract, if_pos rfl]
theorem scalar_mul_membership_iff {ι ρ : Type} {c : ℂ} {y : ι × ρ → ℂ} : c • y ∈ three_way_index_sum_type (ι × ρ) ↔ ∀ j, c • definable_x y j ∈ three_way_index_sum_type ι := by
  refine ⟨fun ⟨m, h⟩ j => ⟨definable_x m j, funext fun i => congrFun h (i, j)⟩, fun h => ?_⟩
  choose m hm using h
  exact ⟨fun p => m p.2 p.1, funext fun p => congrFun (hm p.2) p.1⟩
theorem theta_structure_torus_fourier_theta_series.pow (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) : theta_structure_torus_fourier_theta_series (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) (fun m => ∏ j, χ (definable_x m j)) (extract_witness_from_existential_bounded_field_degree_framework ρ J) (nat_poly_bound_growth_bound_predicates ρ Θ) := by
  obtain ⟨y₀, hy⟩ := Function.ne_iff.1 D.ne
  replace hy : Θ y₀ ≠ 0 := hy
  refine ⟨⟨?_, ?_⟩, ?_, ?_, fun m => ?_, ⟨?_, fun v boolean_component_weight y => ?_⟩, fun m => funext fun y => ?_,
    Function.ne_iff.2 ⟨fun p => y₀ p.1, Finset.prod_ne_zero_iff.2 fun _ _ => hy⟩, fun f hf hl => ?_⟩
  · rw [map_transpose, D.form.ad_L_anticommutes_with]; exact blockDiagonal_neg _
  · rw [mul_closed_in, D.form.sq, map_neg_one_x]
  · rw [mul_closed_in, D.sq, map_neg_one_x]
  · rw [block_diag_commutes_with_conj_transpose, map_transpose, mul_closed_in, mul_closed_in, eq_neg_of_add_eq_zero_left D.sp]
    exact add_eq_zero_iff_eq_neg.2 (blockDiagonal_neg _)
  · simp only [← Finset.prod_mul_distrib, D.prop_to_sign, Finset.prod_const_one]
  · have : ∀ t : Finset ρ, holomorphic_function fun y : ι × ρ → ℂ => ∏ j ∈ t, Θ (definable_x y j) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using poly_const_torus_fourier_theta_series 1
      | insert j t h ih =>
        have := (D.jet_implies.1.comp (LinearMap.funLeft ℂ ℂ fun i => (i, j)) 0).mul ih
        simp only [add_zero, Finset.prod_insert h] at this ⊢; exact this
    exact this _
  · rw [block_matrix_bilinear_form_decomp, ← Finset.sum_neg_distrib, Finset.sum_div, ex_sum_to_prod, nat_poly_bound_growth_bound_predicates, nat_poly_bound_growth_bound_predicates, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => D.jet_implies.2 (definable_x v j) (by rw [← block_matrix_mulVec_pair, ← block_diag_commutes_with_transpose, boolean_component_weight]; rfl) _
  · rw [linear_form_decomposition, Pi.smul_apply, nat_poly_bound_growth_bound_predicates, smul_eq_mul, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => congrFun (D.law (definable_x m j)) _
  · have idempotent_commutes_with_a : ∀ (j : ρ) (x z : ι → ℂ), embed_single_slice j (x + z) = embed_single_slice j x + embed_single_slice j z := fun j x z => by
      ext p; simp only [embed_single_slice, Pi.add_apply]; split_ifs <;> simp
    have h1 : ∀ (j : ρ) (w : ι × ρ → ℂ), definable_x w j = 0 → ∃ c : ℂ, (fun z => f (embed_single_slice j z + w)) = c • Θ := fun j w hw => by
      have e : ∀ z, definable_x (embed_single_slice j z + w) j = z := fun z => by
        ext i; simpa [definable_x, embed_single_slice] using congrFun hw i
      refine D.uniq _ ⟨hf.1.comp ⟨⟨embed_single_slice j, idempotent_commutes_with_a j⟩, fun c x => by ext p; simp [embed_single_slice]⟩ w, fun v boolean_component_weight z => ?_⟩
        fun m => eigenvalue_shift_characterization.2 fun z => ?_
      · have := hf.2 (embed_single_slice j v) (by
          ext ⟨i, j'⟩
          refine congrFun (?_ : definable_x (real_cast_bound_at_level (extract_witness_from_existential_bounded_field_degree_framework ρ J) *ᵥ embed_single_slice j v) j' = I • definable_x (embed_single_slice j v) j') i
          rw [block_diag_commutes_with_transpose, block_matrix_mulVec_pair, single_component_extract]; split_ifs <;> simp [boolean_component_weight]) (embed_single_slice j z + w)
        rwa [bilinear_form_single_site, e, add_right_comm, ← idempotent_commutes_with_a] at this
      · have := eigenvalue_shift_characterization.1 (hl (embed_single_slice j m)) (embed_single_slice j z + w)
        rwa [show cast_vec_int_to_rat (embed_single_slice j m) = embed_single_slice j (cast_vec_int_to_rat m) by ext p; simp [embed_single_slice, int_vec_to_complex_entry], bilinear_form_single_site, e, add_right_comm, ← idempotent_commutes_with_a,
          Finset.prod_eq_single j (fun b _ h => by rw [single_component_extract, if_neg h, D.chi_zero_equals_one]) (by simp), single_component_extract, if_pos rfl] at this
    have h2 : ∀ (y : ι × ρ → ℂ) (t : Finset ρ), f y * Θ y₀ ^ t.card =
        (f fun p => if p.2 ∈ t then y₀ p.1 else y p) * ∏ j ∈ t, Θ (definable_x y j) := fun y t => by
      induction t using Finset.induction_on with
      | empty => simp
      | insert j t h ih =>
        obtain ⟨c, hc⟩ := h1 j (fun p => if p.2 = j then 0 else if p.2 ∈ t then y₀ p.1 else y p) (by ext; simp [definable_x])
        have a1 : (f fun p => if p.2 ∈ t then y₀ p.1 else y p) = c * Θ (definable_x y j) :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [embed_single_slice, definable_x, e, h])) (congrFun hc _)
        have a2 : (f fun p => if p.2 ∈ insert j t then y₀ p.1 else y p) = c * Θ y₀ :=
          Eq.trans (congrArg f (by ext ⟨i, j'⟩; by_cases e : j' = j <;> simp [embed_single_slice, e])) (congrFun hc _)
        rw [Finset.card_insert_of_notMem h, Finset.prod_insert h, pow_succ, ← mul_assoc, ih, a1, a2]; ring
    refine ⟨(f fun p => y₀ p.1) / Θ y₀ ^ Fintype.card ρ, funext fun y => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hy)]
    simpa [nat_poly_bound_growth_bound_predicates] using h2 y Finset.univ
theorem congruence_preserved_under_map_torus_fourier_theta_series {N : ℕ} {X Y : Matrix ι ι ℤ} (h : congruent_mod_n N X Y) : congruent_mod_n N (extract_witness_from_existential_bounded_field_degree_framework ρ X) (extract_witness_from_existential_bounded_field_degree_framework ρ Y) :=
  zmod_matrix_equiv_iff.2 (by rw [reduce_mod_n_eq_map, reduce_mod_n_eq_map, block_diagonal_map, block_diagonal_map, congruence_iff_mod_reduction.1 h])
theorem Val.pow (h : Val σ Θ tiling_type u κ) : Val σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) (fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N)) (κ ^ Fintype.card ρ) :=
  ⟨pow_ne_zero _ h.1, fun N K a b y hy => by
    simp only [nat_poly_bound_growth_bound_predicates, map_prod, h.2 N K a b _ (scalar_mul_membership_iff.1 hy _), Finset.prod_mul_distrib, block_diag_commutes_with_adj, block_matrix_mulVec_pair, Finset.prod_const,
      Finset.card_univ]⟩
theorem spectral_data_structure_torus_fourier_theta_series.pow (h : spectral_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u) : spectral_data_structure_torus_fourier_theta_series (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N) := by
  obtain ⟨κ, V⟩ := h.val
  refine ⟨fun N N' a b => congruence_preserved_under_map_torus_fourier_theta_series (h.galois_equivariant_pair_implies_approx_sequence N N' a b), fun N hN => (h.mul N hN).imp fun k a => ⟨a.1, ?_⟩, _, Val.pow V⟩
  rw [map_transpose, mul_closed_in, mul_closed_in, show k • extract_witness_from_existential_bounded_field_degree_framework ρ Ω = extract_witness_from_existential_bounded_field_degree_framework ρ (k • Ω) from (blockDiagonal_smul k _).symm]; exact congruence_preserved_under_map_torus_fourier_theta_series a.2
theorem diophantine_approximation_pow {N : ℕ} {y y' : ι × ρ → ℂ} {c : ρ → ℂ} (h : ∀ j, matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u N (definable_x y j) (definable_x y' j) (c j)) :
    matrix_entrywise_polynomial_growth_bound (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) (fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N)) N y y' (∏ j, c j) := fun x hx => by
  simp only [linear_form_decomposition, map_prod, h _ _ (scalar_mul_membership_iff.1 hx _), Finset.prod_mul_distrib, block_diag_commutes_with_adj, block_matrix_mulVec_pair]
theorem lifting_data_structure_torus_fourier_theta_series.sieve_structure_pow (S : lifting_data_structure_torus_fourier_theta_series Ω σ Θ tiling_type u κ) : asymptotic_quotient (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N) := by
  intro N y p q a b hN hy hp hq h1 h2
  obtain ⟨χ', J', D'⟩ := S.D'
  choose x hx x0 using fun j => S.F.spectrum_ncard N (y := definable_x y j) fun i => hy (i, j)
  have col : ∀ {p a}, matrix_entrywise_polynomial_growth_bound (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) (fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N)) (2 * N) y p a → ∀ j, ∃ c,
      matrix_entrywise_polynomial_growth_bound Ω σ Θ tiling_type u (2 * N) (definable_x y j) (definable_x p j) c := fun {p a} h j => by
    refine ⟨a * (∏ l ∈ Finset.univ.erase j, L Ω (map_ofReal_formula (u (2 * (2 * N) ^ 2)) *ᵥ x l) tiling_type (definable_x p l)) /
      ∏ l ∈ Finset.univ.erase j, σ (L Ω (x l) Θ (definable_x y l)), fun z hz => ?_⟩
    have e : ∀ l, definable_x (fun r : ι × ρ => Function.update x j z r.2 r.1) l = Function.update x j z l := fun _ => rfl
    have := h (fun r => Function.update x j z r.2 r.1) (scalar_mul_membership_iff.2 fun l => by
      rw [e, Function.update_apply]; split_ifs; exacts [hz, hx l])
    simp only [linear_form_decomposition, map_prod, block_diag_commutes_with_adj, block_matrix_mulVec_pair, e, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), Function.update_self,
      map_mul] at this
    have perm_cond_apply : ∀ F : ρ → (ι → ℂ) → ℂ, ∏ l ∈ Finset.univ.erase j, F l (Function.update x j z l) =
        ∏ l ∈ Finset.univ.erase j, F l (x l) := fun F =>
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    rw [perm_cond_apply fun l w => σ (L Ω w Θ (definable_x y l)), perm_cond_apply fun l w => L Ω (map_ofReal_formula (u (2 * (2 * N) ^ 2)) *ᵥ w) tiling_type (definable_x p l)] at this
    rw [div_mul_eq_mul_div, eq_div_iff (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero σ).2 (x0 l)), this]; ring
  choose c1 g1 using col h1
  choose c2 g2 using col h2
  choose w hw e _ using fun j => S.is_lift_unique hN (fun i => hy (i, j)) (fun i => hp (i, j)) (fun i => hq (i, j)) (g1 j) (g2 j)
  have boolean_component_weight : (fun r : ι × ρ => w r.2 r.1) ∈ three_way_index_sum_type (ι × ρ) := by
    rw [← one_smul ℂ (fun r : ι × ρ => w r.2 r.1)]; exact scalar_mul_membership_iff.2 fun j => by rw [one_smul]; exact hw j
  obtain rfl : q = p + (2 * N : ℂ) • fun r : ι × ρ => w r.2 r.1 := funext fun r => congrFun (e r.2) r.1
  exact ⟨_, boolean_component_weight, rfl, (h2.const (h1.shift D'.pow boolean_component_weight) ⟨fun r => x r.2 r.1, scalar_mul_membership_iff.2 hx, by
    rw [linear_form_decomposition]; exact Finset.prod_ne_zero_iff.2 fun j _ => x0 j⟩).2⟩
def orbit_embedding {ι ρ R : Type} (X : Matrix ι ρ R) : Matrix (ι × ρ) Unit R := Matrix.of fun p _ => X p.1 p.2
def trace_as_unit_matrix {R : Type} [CommRing R] (X : Matrix ρ ρ R) : Matrix Unit Unit R := Matrix.of fun _ _ => X.trace
theorem approximation_condition_torus_fourier_theta_series.pow (l : approximation_condition_torus_fourier_theta_series Ω σ Θ tiling_type u κ v v' s s' B C) : approximation_condition_torus_fourier_theta_series (extract_witness_from_existential_bounded_field_degree_framework ρ Ω) σ (nat_poly_bound_growth_bound_predicates ρ Θ) (nat_poly_bound_growth_bound_predicates ρ tiling_type) (fun N => extract_witness_from_existential_bounded_field_degree_framework ρ (u N))
    (κ ^ Fintype.card ρ) (orbit_embedding v) (orbit_embedding v') (trace_as_unit_matrix s) (trace_as_unit_matrix s') (fun K => orbit_embedding (B K)) fun K => trace_as_unit_matrix (C K) := fun N K a b m hm => by
  have e1 : ∀ (X : Matrix ι ρ ℂ) j, definable_x (orbit_embedding X *ᵥ m) j = X *ᵥ Pi.single j (m ()) := fun X j => by
    ext i; simp [definable_x, orbit_embedding, mulVec, dotProduct, Pi.single_apply]
  have e2 : ∀ X : Matrix ρ ρ ℂ, m ⬝ᵥ trace_as_unit_matrix X *ᵥ m = ∑ j, Pi.single j (m ()) ⬝ᵥ X *ᵥ Pi.single j (m ()) := fun X => by
    simp [trace_as_unit_matrix, mulVec, dotProduct, Pi.single_apply, trace, Finset.mul_sum, Finset.sum_mul]
  have g_inverse_lipschitz : trace_as_unit_matrix s' - lifting_with_ring_hom (trace_as_unit_matrix (C K)) = trace_as_unit_matrix (s' - lifting_with_ring_hom (C K)) := by ext; simp [trace_as_unit_matrix, lifting_with_ring_hom, trace]
  obtain ⟨n, hn⟩ := hm
  convert diophantine_approximation_pow (y := orbit_embedding v *ᵥ m) (y' := orbit_embedding (v' - lifting_with_ring_hom (B K)) *ᵥ m) fun j => (e1 _ j).symm ▸ (e1 _ j).symm ▸
    l N K a b (Pi.single j (m ())) ⟨Pi.single j (n ()), by
      ext i; by_cases h : i = j <;> simp [int_vec_to_complex_entry, h]; exact congrFun hn ()⟩ using 1
  · rfl
  beta_reduce
  rw [g_inverse_lipschitz, e2, e2, block_matrix_bilinear_form_decomp, show lifting_with_ring_hom (orbit_embedding (B K)) = orbit_embedding (lifting_with_ring_hom (B K)) from rfl]
  simp only [e1, Finset.prod_div_distrib, Finset.prod_mul_distrib, ← map_prod, ← ex_sum_to_prod, ← Finset.sum_div,
    Finset.sum_add_distrib, Finset.prod_const, Finset.card_univ]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
