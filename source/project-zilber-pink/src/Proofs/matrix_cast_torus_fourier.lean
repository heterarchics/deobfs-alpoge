import Proofs.block_diagonal_projection
set_option autoImplicit false

noncomputable section
namespace matrix_quadratic_form_bounds.torus_fourier_theta_series
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}

def mod_p_map (K : Type) [Field K] {a b : Type} (X : Matrix a b ℚ) : Matrix a b K := X.map Rat.cast
def scaled_sum_in_span (K : Type) [Field K] {a b : Type} (U : Submodule ℚ (Matrix a b ℚ)) : Submodule K (Matrix a b K) :=
  Submodule.span K (mod_p_map K '' (U : Set (Matrix a b ℚ)))
def matrix_of_pair_index {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : Matrix ι ρ R := Matrix.of fun i j => Y (i, j) ()
theorem matrix_of_pair_index_roundtrip {ι ρ R : Type} (Y : Matrix (ι × ρ) Unit R) : orbit_embedding (matrix_of_pair_index Y) = Y := rfl
theorem complex_conjugate_subtraction {ι ρ : Type} (X Y : Matrix ι ρ ℂ) : orbit_embedding (X - Y) = orbit_embedding X - orbit_embedding Y := rfl
theorem complex_conjugate_smul {ι ρ : Type} (c : ℂ) (X : Matrix ι ρ ℂ) : orbit_embedding (c • X) = c • orbit_embedding X := rfl
theorem rat_matrix_det_mul {K : Type} [Field K] [CharZero K] {a b c : Type} [Fintype b] (X : Matrix a b ℚ) (Y : Matrix b c ℚ) :
    mod_p_map K (X * Y) = mod_p_map K X * mod_p_map K Y := Matrix.map_mul (f := Rat.castHom K)
theorem matrix_cast_injective {K : Type} [Field K] [CharZero K] {a b : Type} {X Y : Matrix a b ℚ} (h : mod_p_map K X = mod_p_map K Y) : X = Y := by
  ext i j; exact Rat.cast_injective (congrFun (congrFun h i) j)
theorem matrix_int_cast_compat {a b : Type} (X : Matrix a b ℤ) : mod_p_map ℂ (X.map Int.cast) = lifting_with_ring_hom X := by ext; simp [lifting_with_ring_hom, mod_p_map]
theorem constant_family_matrix_cast {a b : Type} [Fintype a] [Fintype b] (X : Matrix a b ℚ) : shift_le_out fun _ => mod_p_map ℂ X := by
  obtain ⟨N, hN, m, h⟩ := rational_vector_has_rational_scaling fun p : a × b => X p.1 p.2
  exact ⟨N, hN, fun _ => ⟨Matrix.of fun i j => m (i, j), by ext i j; exact (congrFun h (i, j)).symm⟩⟩
theorem shift_le_out.proportional_entries_from {a b : Type} {X : ℕ → Matrix a b ℂ} (h : shift_le_out X) (K : ℕ) : ∃ Y, X K = mod_p_map ℂ Y := by
  obtain ⟨D, hD, h⟩ := h
  obtain ⟨Z, e⟩ := h K
  refine ⟨(D : ℚ)⁻¹ • Z.map Int.cast, ?_⟩
  rw [← inv_smul_smul₀ (show (D : ℂ) ≠ 0 by exact_mod_cast hD.ne') (X K), e]; ext; simp [mod_p_map, lifting_with_ring_hom]
def span_implies (π : Matrix (ι × ρ) (ι × ρ) ℚ) : Submodule ℚ (Matrix ι ρ ℚ) where
  carrier := {x | π * orbit_embedding x = orbit_embedding x}
  zero_mem' := Matrix.mul_zero π
  add_mem' h h' := (Matrix.mul_add π _ _).trans (congrArg₂ (· + ·) h h')
  smul_mem' c _ h := (Matrix.mul_smul π c _).trans (congrArg (c • ·) h)
def monotone_sub {ι ρ R : Type} (π : Matrix (ι × ρ) (ι × ρ) R) (q : ι × ρ) : Matrix ι ρ R := Matrix.of fun i j => π (i, j) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem column_of_idempotent_is_fixed_point {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) (q : ι × ρ) : monotone_sub π q ∈ span_implies π := by
  ext p k; exact congrFun (congrFun h p) q
omit [DecidableEq ι] [DecidableEq ρ] in
theorem fixed_point_membership_iff {K : Type} [Field K] [CharZero K] {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) {X : Matrix ι ρ K} :
    X ∈ scaled_sum_in_span K (span_implies π) ↔ mod_p_map K π * orbit_embedding X = orbit_embedding X := by
  refine ⟨fun hX => ?_, fun e => ?_⟩
  · induction hX using Submodule.span_induction with
    | mem x hx => obtain ⟨y, hy, rfl⟩ := hx; exact (rat_matrix_det_mul π (orbit_embedding y)).symm.trans (congrArg (mod_p_map K) hy)
    | zero => exact Matrix.mul_zero _
    | add x y _ _ a b => exact (Matrix.mul_add _ _ _).trans (congrArg₂ (· + ·) a b)
    | smul c x _ a => exact (Matrix.mul_smul _ c _).trans (congrArg (c • ·) a)
  · have : X = ∑ q : ι × ρ, X q.1 q.2 • mod_p_map K (monotone_sub π q) := by
      ext i j; simpa [Matrix.sum_apply, mul_apply, mod_p_map, monotone_sub, orbit_embedding, mul_comm] using (congrFun (congrFun e (i, j)) ()).symm
    rw [this]
    exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, column_of_idempotent_is_fixed_point h q, rfl⟩)
def V_intersect_E_trivial (ι ρ : Type) : (ι × ρ → ℚ) ≃ₗ[ℚ] Matrix ι ρ ℚ where
  toFun y := Matrix.of fun i j => y (i, j)
  invFun X p := X p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
theorem fixed_point_dim_equals_trace {π : Matrix (ι × ρ) (ι × ρ) ℚ} (h : π * π = π) : (Module.finrank ℚ (span_implies π) : ℚ) = π.trace := by
  have : LinearMap.IsProj (span_implies π) ((V_intersect_E_trivial ι ρ).conj (toLin' π)) :=
    ⟨fun x => show π * (π * orbit_embedding x) = π * orbit_embedding x by rw [← Matrix.mul_assoc, h], fun x hx => congrArg matrix_of_pair_index hx⟩
  rw [← this.trace, LinearMap.trace_conj', trace_toLin'_eq]
theorem rational_projection_onto_submodule (B : Submodule ℚ (Matrix ι ρ ℚ)) {O : Matrix ι ι ℚ} {ε : ℚ} (hO : Oᵀ = ε • O)
    (nd : ∀ x ∈ B, (∀ y ∈ B, (xᵀ * (O * y)).trace = 0) → x = 0) :
    ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, π * π = π ∧ πᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ O = extract_witness_from_existential_bounded_field_degree_framework ρ O * π ∧ B = span_implies π := by
  let β : LinearMap.BilinForm ℚ (Matrix ι ρ ℚ) := LinearMap.mk₂ ℚ (fun x y => (xᵀ * (O * y)).trace)
    (by simp [Matrix.add_mul]) (by simp) (by simp [Matrix.mul_add]) (by simp)
  have zeta_norm_bounds : β.IsRefl := fun x y h => by
    change (yᵀ * (O * x)).trace = 0
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hO, Matrix.mul_assoc, Matrix.smul_mul,
      Matrix.mul_smul, trace_smul, show (xᵀ * (O * y)).trace = 0 from h, smul_zero]
  have c : IsCompl B (β.orthogonal B) := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint zeta_norm_bounds).2
    (Submodule.disjoint_def.2 fun x a b => nd x a fun y hy => zeta_norm_bounds _ _ (b y hy))
  obtain ⟨f, f1, f2⟩ : ∃ f : Matrix ι ρ ℚ →ₗ[ℚ] Matrix ι ρ ℚ, (∀ x ∈ B, f x = x) ∧ ∀ x ∈ β.orthogonal B, f x = 0 :=
    ⟨LinearMap.ofIsCompl c B.subtype 0, fun x h => LinearMap.ofIsCompl_apply_left c ⟨x, h⟩,
      fun x h => LinearMap.ofIsCompl_apply_right c ⟨x, h⟩⟩
  have l_fixes_vector_c : ∀ x, f x ∈ B ∧ x - f x ∈ β.orthogonal B := fun x => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (c.sup_eq_top ▸ Submodule.mem_top (x := x))
    rw [map_add, f1 a ha, f2 b hb, add_zero, add_sub_cancel_left]; exact ⟨ha, hb⟩
  obtain ⟨π, hπ⟩ : ∃ π : Matrix (ι × ρ) (ι × ρ) ℚ, ∀ x, π * orbit_embedding x = orbit_embedding (f x) :=
    ⟨LinearMap.toMatrix' ((V_intersect_E_trivial ι ρ).symm.conj f), fun x => by
      ext p k; exact congrFun (LinearMap.toMatrix'_mulVec ((V_intersect_E_trivial ι ρ).symm.conj f) ((V_intersect_E_trivial ι ρ).symm x)) p⟩
  have ext : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℚ, (∀ x y : Matrix ι ρ ℚ, (orbit_embedding x)ᵀ * (X * orbit_embedding y) = (orbit_embedding x)ᵀ * (Y * orbit_embedding y)) →
      X = Y := fun X Y h => by
    ext p q; simpa [mul_apply, orbit_embedding, monotone_sub, one_apply] using congrFun (congrFun (h (monotone_sub 1 p) (monotone_sub 1 q)) ()) ()
  refine ⟨π, ext _ _ fun x y => by rw [Matrix.mul_assoc, hπ, hπ, f1 _ (l_fixes_vector_c y).1], ext _ _ fun x y => ?_,
    Submodule.ext fun x => ⟨fun h => (hπ x).trans (by rw [f1 x h]), fun h => ?_⟩⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ πᵀ, ← transpose_mul, hπ, hπ, kronecker_mul_compat, kronecker_mul_compat, transpose_kronecker_product, transpose_kronecker_product]
    have a : β _ _ = 0 := (l_fixes_vector_c y).2 _ (l_fixes_vector_c x).1
    have b : β _ _ = 0 := zeta_norm_bounds _ _ ((l_fixes_vector_c x).2 _ (l_fixes_vector_c y).1)
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at a b
    ext; exact a.trans b.symm
  · rw [show x = f x from congrArg matrix_of_pair_index (h.symm.trans (hπ x))]; exact (l_fixes_vector_c x).1
theorem unit_index_convergence_lift {a : Type} [Fintype a] {X : ℕ → Matrix a Unit ℂ}
    (h : ∀ q, theta_function_properties_trace_identities_and_valuation_bounds fun K => (Matrix.of fun _ _ => X K q () : Matrix Unit Unit ℂ)) : theta_function_properties_trace_identities_and_valuation_bounds X := fun N hN => by
  choose K₀ h0 h using fun q => h q N hN
  refine ⟨∏ q, K₀ q, Finset.prod_pos fun q _ => h0 q, fun K a b => ?_⟩
  choose Z e using fun q => h q K a ((Finset.dvd_prod_of_mem _ (Finset.mem_univ q)).trans b)
  exact ⟨Matrix.of fun q _ => Z q () (), by ext q k; exact congrFun (congrFun (e q) ()) ()⟩
omit [DecidableEq ι] [DecidableEq ρ] in
theorem antisymmetric_trace_identity {O : Matrix ι ι ℂ} (hO : Oᵀ = -O) {μ : Matrix ρ ρ ℂ} (hμ : μ.IsSymm) (x y : Matrix ι ρ ℂ) :
    ((yᵀ * O * x - xᵀ * O * y) * μ).trace = -2 * (xᵀ * (O * (y * μ))).trace := by
  rw [Matrix.sub_mul, trace_sub, ← trace_transpose (yᵀ * O * x * μ), transpose_mul, hμ.eq, trace_mul_comm]
  simp [hO, Matrix.mul_assoc]; ring
def lie_adjugation_intertwining (Ω : Matrix ι ι ℤ) (c : ℂ) (a : Matrix ι ι ℂ) (v : Matrix ι ρ ℂ) (S : Matrix ρ ρ ℂ) : block_matrix_type ι ρ ℂ :=
  fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * map_ofReal_formula Ω)) 0) (fromBlocks (-c • 1) S 0 (c • 1))
theorem unit_factor_two {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ tiling_type : (ι → ℂ) → ℂ} (D : theta_structure_torus_fourier_theta_series Ω χ J Θ) (D' : theta_structure_torus_fourier_theta_series Ω χ' J' tiling_type)
    (F : good_pair_conditions_torus_fourier_theta_series Ω Θ) (F' : good_pair_conditions_torus_fourier_theta_series Ω tiling_type) {v v' : Matrix ι ρ ℝ} {s s' : Matrix ρ ρ ℂ} {U : ℕ → block_matrix_type ι ρ ℤ}
    (M : symplectic_family_condition Ω σ Θ tiling_type (v.map ofReal) (v'.map ofReal) s s' U) (at_5 : s.IsSymm) (star_right_inverse : s'.IsSymm) (pos : (-(over_morphism_component_properties Ω * J)).PosDef)
    {B : Submodule ℚ (Matrix ι ρ ℚ)} {L : Submodule ℚ (Matrix ρ ρ ℚ)} {O : Matrix ι ι ℚ} (hO : O = Ω.map Int.cast)
    (hL : ∀ S ∈ L, S.IsSymm) (hB : ∀ x ∈ B, ∀ y ∈ B, yᵀ * O * x - xᵀ * O * y ∈ L) (left_kernel_of_one_minus_eps : ∀ b ∈ B, J * mod_p_map ℝ b ∈ scaled_sum_in_span ℝ B)
    (boolean_component_weight : v ∈ scaled_sum_in_span ℝ B) (hs : s ∈ scaled_sum_in_span ℂ L) : ∃ (b₀ : Matrix ι ρ ℚ) (c₀ : Matrix ρ ρ ℚ) (B' : Submodule ℚ (Matrix ι ρ ℚ))
      (𝒯 : Set (Matrix ι ι ℚ)) (b : ℕ → Matrix ι ρ ℚ) (c : ℕ → Matrix ρ ρ ℚ) (d : ℕ → block_matrix_type ι ρ ℤ), c₀.IsSymm ∧
      Module.finrank ℚ B' = Module.finrank ℚ B ∧ (∀ X ∈ 𝒯, J' * mod_p_map ℝ X = mod_p_map ℝ X * J') ∧
      (∀ a, (∀ X ∈ 𝒯, a * X = X * a) → ∀ x ∈ B', a * x ∈ B') ∧ (∀ x ∈ B', ∀ y ∈ B', yᵀ * O * x - xᵀ * O * y ∈ L) ∧
      v' + mod_p_map ℝ b₀ ∈ scaled_sum_in_span ℝ B' ∧ s' + (mod_p_map ℂ c₀ + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * map_ofReal_formula Ω * mod_p_map ℂ b₀ -
        (mod_p_map ℂ b₀)ᵀ * map_ofReal_formula Ω * v'.map ofReal)) ∈ scaled_sum_in_span ℂ L ∧ (∀ K, b K ∈ B' ∧ c K ∈ L) ∧ (shift_le_out fun K => mod_p_map ℂ (b K)) ∧
      (shift_le_out fun K => mod_p_map ℂ (c K)) ∧
      (theta_function_properties_trace_identities_and_valuation_bounds fun K => ad_cubed_eq_ad Ω 1 (mod_p_map ℂ b₀) (mod_p_map ℂ c₀) * map_ofReal_formula (U K) - ad_cubed_eq_ad Ω 1 (mod_p_map ℂ (b K)) (mod_p_map ℂ (c K)) * map_ofReal_formula (d K)) ∧
      ∀ x ∈ B, ∃ (x' : ℕ → Matrix ι ρ ℚ) (k : ℕ → ℤ), (∀ K, x' K ∈ B') ∧ (shift_le_out fun K => mod_p_map ℂ (x' K)) ∧
        ∀ (t : ℂ) a (a' : ℕ → Matrix ι ι ℂ) S, (theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (U K).toBlocks₁₁ * a - a' K * map_ofReal_formula (U K).toBlocks₁₁) →
          theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (d K) * lie_adjugation_intertwining Ω t a (mod_p_map ℂ x) S - lie_adjugation_intertwining Ω t (a' K) (mod_p_map ℂ (x' K)) ((k K : ℂ) • S) * map_ofReal_formula (d K) := by
  have q_maps_into_valuation_subring : mod_p_map ℂ O = map_ofReal_formula Ω := hO ▸ matrix_int_cast_compat Ω
  have h_sub_mem : mod_p_map ℝ O = over_morphism_component_properties Ω := by rw [hO]; ext; simp [mod_p_map, int_matrix_to_real_entry]
  have over_spec_of : (map_ofReal_formula Ω)ᵀ = -map_ofReal_formula Ω := by rw [← int_to_complex_matrix_transpose, D.form.ad_L_anticommutes_with, map_neg]
  have subalgebra_on_X : extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = -1 := by rw [mul_closed_in, ← map_mul, D.form.sq, map_neg, map_one, map_neg_one_x]
  have can : ∀ X Y : Matrix (ι × ρ) (ι × ρ) ℂ, extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * X = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * Y → X = Y := fun X Y h => by
    simpa [← mul_assoc, subalgebra_on_X] using congrArg (extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * ·) h
  have complexity_class_axioms_instance : ∀ {π : Matrix (ι × ρ) (ι × ρ) ℚ} {X : Matrix ι ρ ℝ}, mod_p_map ℝ π * orbit_embedding X = orbit_embedding X ↔
      mod_p_map ℂ π * orbit_embedding (X.map ofReal) = orbit_embedding (X.map ofReal) := by
    simp [← Matrix.ext_iff, mul_apply, mod_p_map, orbit_embedding, ← ofReal_inj]
  have neg_j_times_tau : ∀ {a : Type} [Fintype a] {π : Matrix (a × ρ) (a × ρ) ℚ} {x : Matrix a ρ ℚ}, x ∈ span_implies π ↔
      mod_p_map ℂ π * orbit_embedding (mod_p_map ℂ x) = orbit_embedding (mod_p_map ℂ x) := fun {_ _ π x} =>
    ⟨fun h => (rat_matrix_det_mul π (orbit_embedding x)).symm.trans (congrArg (mod_p_map ℂ) h), fun h => matrix_cast_injective ((rat_matrix_det_mul π (orbit_embedding x)).trans h)⟩
  have countable_alg_closed : ∀ x y : Matrix ι ρ ℚ, mod_p_map ℂ (yᵀ * O * x - xᵀ * O * y) =
      (mod_p_map ℂ y)ᵀ * map_ofReal_formula Ω * mod_p_map ℂ x - (mod_p_map ℂ x)ᵀ * map_ofReal_formula Ω * mod_p_map ℂ y := fun x y => by rw [← q_maps_into_valuation_subring]; ext; simp [mod_p_map, mul_apply]
  obtain ⟨π, p1, p2, rfl⟩ := rational_projection_onto_submodule B (O := O) (ε := -1) (by rw [hO, ← transpose_map, D.form.ad_L_anticommutes_with]; ext; simp)
    fun x hx h => by
      have h1 : ∀ Y ∈ scaled_sum_in_span ℝ B, ((mod_p_map ℝ x)ᵀ * (over_morphism_component_properties Ω * Y)).trace = 0 := fun Y hY => by
        induction hY using Submodule.span_induction with
        | mem y hy =>
          obtain ⟨y, hy, rfl⟩ := hy
          simpa [← h_sub_mem, trace, mul_apply, mod_p_map] using congrArg (Rat.cast : ℚ → ℝ) (h y hy)
        | zero => simp
        | add x y _ _ a b => simp [Matrix.mul_add, a, b]
        | smul c x _ a => simp [a]
      have h2 := (pos.posSemidef.conjTranspose_mul_mul_same (mod_p_map ℝ x)).trace_eq_zero_iff.1 (by
        simpa [Matrix.mul_assoc] using h1 _ (left_kernel_of_one_minus_eps x hx))
      ext i j
      by_contra h0
      refine (pos.dotProduct_mulVec_pos (x := (mod_p_map ℝ x).col j) fun e => h0 (by simpa [mod_p_map] using congrFun e i)).ne' ?_
      rw [Matrix.mul_assoc] at h2; exact congrFun (congrFun h2 j) j
  obtain ⟨p, q_bracket_bound, -, rfl⟩ := rational_projection_onto_submodule L (O := 1) (ε := 1) (by simp) fun x hx h =>
    trace_conjTranspose_mul_self_eq_zero_iff.1 (by simpa using h x hx)
  have bound_iterated : ∀ {a : Type} [Fintype a] [DecidableEq a], shift_le_out fun _ : ℕ => (1 : Matrix a a ℂ) := by
    intro a _ _; simpa using inverse_integer_matrix_bounded fun _ => (1 : Matrix a a ℤ)
  obtain ⟨n, hn, one_point_weighted_sum_probabilistic_independence_bounds⟩ := bound_iterated.sub_2 (constant_family_matrix_cast p)
  obtain ⟨Z, one_point_weighted_sum_probabilistic_independence_bounds⟩ := one_point_weighted_sum_probabilistic_independence_bounds 0
  let μ : ρ × ρ → Matrix ρ ρ ℤ := fun q => monotone_sub Zᵀ q + (monotone_sub Zᵀ q)ᵀ
  have μs : ∀ q, (μ q).IsSymm := fun q => isSymm_add_transpose_self _
  have μ1 : ∀ q (X : Matrix ρ ρ ℂ), (X * lifting_with_ring_hom (μ q)).trace = n * ((1 - mod_p_map ℂ p) * orbit_embedding (X + Xᵀ) : Matrix _ Unit ℂ) q () :=
    fun q X => by
      rw [← smul_eq_mul (n : ℂ), ← Matrix.smul_apply, ← Matrix.smul_mul, show (n : ℂ) • (1 - mod_p_map ℂ p) = lifting_with_ring_hom Z from one_point_weighted_sum_probabilistic_independence_bounds]
      simp only [μ, monotone_sub, lifting_with_ring_hom, orbit_embedding, trace, diag_apply, mul_apply, map_apply, of_apply, Matrix.add_apply, transpose_apply,
        Fintype.sum_prod_type, Int.cast_add, mul_add, add_mul, Finset.sum_add_distrib, mul_comm (X _ _)]
      rw [add_comm, Finset.sum_comm (f := fun i j => (Z q (i, j) : ℂ) * X j i)]
  have n0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have μ2 : ∀ {X : Matrix ρ ρ ℂ}, X.IsSymm → ((∀ q, (X * lifting_with_ring_hom (μ q)).trace = 0) ↔ mod_p_map ℂ p * orbit_embedding X = orbit_embedding X) := fun {X} h => by
    simp only [μ1, h.eq, mul_eq_zero_iff_left n0, show orbit_embedding (X + X) = orbit_embedding X + orbit_embedding X from rfl, Matrix.mul_add, Matrix.add_apply,
      add_self_eq_zero, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, sub_eq_zero]
    exact ⟨fun h => by ext q k; exact (h q).symm, fun h q => by rw [h]⟩
  have block_extract_lower_right : ∀ x y : Matrix ι ρ ℂ, (yᵀ * map_ofReal_formula Ω * x - xᵀ * map_ofReal_formula Ω * y).IsSymm := fun x y => by
    simp [IsSymm, over_spec_of, Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  have lifted_derivation_apply : ∀ (x y : Matrix ι ρ ℂ) (ν : Matrix ρ ρ ℂ), (xᵀ * (map_ofReal_formula Ω * (y * ν))).trace =
      ((orbit_embedding x)ᵀ * (extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * (basis_diagonalization ι ν * orbit_embedding y)) : Matrix Unit Unit ℂ) () () := fun x y ν => by
    rw [← block_diag_mul_compat, kronecker_mul_compat, transpose_kronecker_product]; rfl
  have lie_adjoint_and_bilinear_forms : (mod_p_map ℂ π)ᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * mod_p_map ℂ π := by
    have := congrArg (mod_p_map ℂ) p2
    rwa [rat_matrix_det_mul, rat_matrix_det_mul, show mod_p_map ℂ (extract_witness_from_existential_bounded_field_degree_framework ρ O) = extract_witness_from_existential_bounded_field_degree_framework ρ (mod_p_map ℂ O) from block_diagonal_map (Rat.castHom ℂ) O, q_maps_into_valuation_subring] at this
  obtain ⟨κ, V⟩ := M.am.val
  obtain ⟨v₁, h₁, l₁⟩ := M.homogenize_with_none D' V
  obtain ⟨π', b₀, h_wronskian_pair, sign_form, r1, r2, minimum_exponential_sum_implies_zero_derivative, e, fin24_to_fin4_integer_table, hb, ε, H⟩ := extended_projection_lattice_theorem D D' ⟨⟨_, _, D⟩, ⟨_, _, D'⟩, h₁, v₁, F, F'⟩ l₁
    (fun _ _ => ofReal_im _) (fun _ _ => ofReal_im _) (constant_family_matrix_cast π) (by rw [← rat_matrix_det_mul, p1]) lie_adjoint_and_bilinear_forms (by
      have a : mod_p_map ℂ π * (extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J) * mod_p_map ℂ π) = extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J) * mod_p_map ℂ π := by
        ext x y
        have := complexity_class_axioms_instance.1 ((fixed_point_membership_iff p1).1 (left_kernel_of_one_minus_eps _ (column_of_idempotent_is_fixed_point p1 y)))
        rw [show (J * mod_p_map ℝ (monotone_sub π y)).map ofReal = real_cast_bound_at_level J * monotone_sub (mod_p_map ℂ π) y by ext; simp [mul_apply, mod_p_map, monotone_sub, real_matrix_to_complex_entry],
          ← kronecker_mul_compat] at this
        exact congrFun (congrFun this x) ()
      have b : (extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J))ᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) = -(extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω) * extract_witness_from_existential_bounded_field_degree_framework ρ (real_cast_bound_at_level J)) := by
        simpa only [map_add, map_mul, real_to_complex_matrix_transpose, ofReal_conj_compatibility, block_diag_commutes_with_transpose, block_diag_commutes_with_adj, map_zero, add_eq_zero_iff_eq_neg] using
          congrArg real_cast_bound_at_level (D.pow (ρ := ρ)).sp
      have c := congrArg (fun X => Xᵀ * extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω)) a
      simp only [transpose_mul, mul_assoc, lie_adjoint_and_bilinear_forms, b] at c
      rw [← mul_assoc _ (extract_witness_from_existential_bounded_field_degree_framework ρ (map_ofReal_formula Ω)), b, neg_mul, mul_neg, mul_neg, neg_inj, mul_assoc, ← mul_assoc, ← mul_assoc _ (extract_witness_from_existential_bounded_field_degree_framework _ _),
        lie_adjoint_and_bilinear_forms, mul_assoc, mul_assoc, a, ← mul_assoc (mod_p_map ℂ π)ᵀ, lie_adjoint_and_bilinear_forms, mul_assoc _ (mod_p_map ℂ π)] at c
      exact (can _ _ c).symm) (complexity_class_axioms_instance.1 ((fixed_point_membership_iff p1).1 boolean_component_weight))
  replace H := fun q => H (μ q) (μs q) (can _ _ (by
      rw [← mul_assoc, ← mul_assoc, ← lie_adjoint_and_bilinear_forms, mul_assoc, mul_assoc, mul_zero]
      ext x y
      have := (μ2 (block_extract_lower_right _ _)).2 (countable_alg_closed _ _ ▸ neg_j_times_tau.1 (hB _ (column_of_idempotent_is_fixed_point p1 x) _ (column_of_idempotent_is_fixed_point p1 y))) q
      rw [antisymmetric_trace_identity over_spec_of (μ := lifting_with_ring_hom (μ q)) ((μs q).map _), mul_eq_zero_iff_left (by norm_num), lifted_derivation_apply] at this
      exact this)) ((μ2 at_5).2 ((fixed_point_membership_iff q_bracket_bound).1 hs) q)
  obtain ⟨π', rfl⟩ := h_wronskian_pair.proportional_entries_from 0
  obtain ⟨b₀, hb₀⟩ := sign_form.neg_2.proportional_entries_from 0
  obtain rfl := neg_eq_iff_eq_neg.1 hb₀
  have single_dot_prod : π' * π' = π' := matrix_cast_injective ((rat_matrix_det_mul _ _).trans r1)
  have h_q_exists_2 : mod_p_map ℂ p * mod_p_map ℂ p = mod_p_map ℂ p := by rw [← rat_matrix_det_mul, q_bracket_bound]
  choose! k hk using fun K (hK : 0 < K) => ring_aut_maps_rational_exponent σ hK
  obtain ⟨n₁, e₄, f₁⟩ := M.submatrix_2 D.form hk
  have unit_submodule_one := inverse_integer_matrix_bounded fun _ => Ω
  have bu := inverse_integer_matrix_bounded fun K => (U K).toBlocks₁₁
  have left_gap_positive_part_langlands_T_sequence_bounds := pred2_of_int_matrix_seq fun K => matrix_offdiag_left (U K)
  have embed_left_real := pred2_of_int_matrix_seq fun K => matrix_offdiag_right (U K)
  have index_three := constant_family_matrix_cast b₀
  have h_shift_le : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, shift_le_out X → shift_le_out fun K => orbit_embedding (X K) := fun h =>
    h.submatrix_2 (fun (p : _ × ρ) (_ : Unit) => p.1) fun p _ => p.2
  have shift_le_out_preserved : ∀ {a : Type} {X : ℕ → Matrix (a × ρ) Unit ℂ}, shift_le_out X → shift_le_out fun K => matrix_of_pair_index (X K) := fun h =>
    h.submatrix_2 (fun i j => (i, j)) fun _ _ => ()
  have h_cost_structure_3 : ∀ {a : Type} {X : ℕ → Matrix a ρ ℂ}, (theta_function_properties_trace_identities_and_valuation_bounds fun K => orbit_embedding (X K)) → theta_function_properties_trace_identities_and_valuation_bounds X := fun h =>
    h.submatrix_2 (fun i j => (i, j)) fun _ _ => ()
  have h_log_level_div_2 := ((embed_left_real.add embed_left_real.T).add (((left_gap_positive_part_langlands_T_sequence_bounds.T.mul unit_submodule_one).mul index_three).sub_2 ((index_three.T.mul unit_submodule_one).mul left_gap_positive_part_langlands_T_sequence_bounds))).bounded_div_instance two_pos
  obtain ⟨s₁, hs₁⟩ : ∃ s₁, s₁ = s' + (2 : ℂ)⁻¹ • ((v'.map ofReal)ᵀ * map_ofReal_formula Ω * mod_p_map ℂ b₀ - (mod_p_map ℂ b₀)ᵀ * map_ofReal_formula Ω * v'.map ofReal) :=
    ⟨_, rfl⟩
  have h_eval_expand : theta_function_properties_trace_identities_and_valuation_bounds fun K => (1 - mod_p_map ℂ p) * orbit_embedding s₁ - (1 - mod_p_map ℂ p) * orbit_embedding (((2 : ℕ) : ℂ)⁻¹ • (lifting_with_ring_hom (matrix_offdiag_right (U K)) + (lifting_with_ring_hom (matrix_offdiag_right (U K)))ᵀ +
      ((lifting_with_ring_hom (matrix_offdiag_left (U K)))ᵀ * map_ofReal_formula Ω * mod_p_map ℂ b₀ - (mod_p_map ℂ b₀)ᵀ * map_ofReal_formula Ω * lifting_with_ring_hom (matrix_offdiag_left (U K))))) :=
    unit_index_convergence_lift fun q => (((H q).2.bounded_div_instance hn).bounded_div_instance two_pos).congr fun K _ => by
      ext
      simp only [trace_as_unit_matrix, of_apply, Matrix.smul_apply, μ1, smul_eq_mul, inv_mul_cancel_left₀ n0]
      rw [← smul_eq_mul, ← Matrix.smul_apply, ← Matrix.mul_smul, ← Matrix.mul_sub, ← complex_conjugate_subtraction, ← complex_conjugate_smul]
      refine congrArg (fun X => ((1 - mod_p_map ℂ p) * orbit_embedding X : Matrix _ Unit ℂ) q ()) ?_
      simp only [hs₁, transpose_add, transpose_sub, transpose_mul, transpose_neg, transpose_transpose, over_spec_of, star_right_inverse.eq,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, Nat.cast_ofNat]
      module
  obtain ⟨c₀, hc₀⟩ := (shift_le_out_preserved (constant_matrix_bounded h_eval_expand ((bound_iterated.sub_2 (constant_family_matrix_cast p)).mul (h_shift_le h_log_level_div_2))).neg_2).proportional_entries_from 0
  replace hc₀ : orbit_embedding (mod_p_map ℂ c₀) = -((1 - mod_p_map ℂ p) * orbit_embedding s₁) := (congrArg orbit_embedding hc₀).symm
  have m1 : s₁ + mod_p_map ℂ c₀ ∈ scaled_sum_in_span ℂ (span_implies p) := (fixed_point_membership_iff q_bracket_bound).2 (by
    rw [show orbit_embedding (s₁ + mod_p_map ℂ c₀) = orbit_embedding s₁ + orbit_embedding (mod_p_map ℂ c₀) from rfl, hc₀]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, h_q_exists_2])
  have anticommutator_eq_scalar := shift_le_out_preserved (h_wronskian_pair.mul (h_shift_le left_gap_positive_part_langlands_T_sequence_bounds))
  have h_ceil_bound_6 := shift_le_out_preserved ((constant_family_matrix_cast p).mul (h_shift_le h_log_level_div_2))
  choose b hb' using anticommutator_eq_scalar.proportional_entries_from
  choose c hc' using h_ceil_bound_6.proportional_entries_from
  have ε' : theta_function_properties_trace_identities_and_valuation_bounds fun K => lifting_with_ring_hom (matrix_offdiag_left (U K)) + mod_p_map ℂ b₀ - mod_p_map ℂ (b K) := h_cost_structure_3 (ε.neg_2.congr fun K _ => by
    rw [← hb']; ext; simp [orbit_embedding, matrix_of_pair_index, Matrix.sub_mul]; ring)
  have h_substitution_2 := h_cost_structure_3 (X := fun K => ((2 : ℕ) : ℂ)⁻¹ • (lifting_with_ring_hom (matrix_offdiag_right (U K)) + (lifting_with_ring_hom (matrix_offdiag_right (U K)))ᵀ +
      ((lifting_with_ring_hom (matrix_offdiag_left (U K)))ᵀ * map_ofReal_formula Ω * mod_p_map ℂ b₀ - (mod_p_map ℂ b₀)ᵀ * map_ofReal_formula Ω * lifting_with_ring_hom (matrix_offdiag_left (U K)))) + mod_p_map ℂ c₀ - mod_p_map ℂ (c K)) (h_eval_expand.neg_2.congr fun K _ => by
    rw [← hc', neg_sub, sub_eq_add_neg _ (_ * orbit_embedding s₁), ← hc₀, Matrix.sub_mul, Matrix.one_mul, sub_add_eq_add_sub]; rfl)
  have product_height : ∀ K, map_ofReal_formula (general_block_matrix (U K).toBlocks₁₁ (0 : Matrix ι ρ ℤ) 0 (k K) 0) = general_block_matrix (map_ofReal_formula (U K).toBlocks₁₁) 0 0 (k K : ℂ) 0 :=
    fun K => by ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, int_matrix_to_complex_entry, one_apply, -zsmul_eq_mul, smul_one_eq_diagonal, diagonal_apply]
  have s0 : ∀ {a : Type} (X : ℕ → Matrix a a ℂ), theta_function_properties_trace_identities_and_valuation_bounds fun K => X K - X K := fun X N _ =>
    ⟨1, one_pos, fun K _ _ => ⟨0, by ext; simp [lifting_with_ring_hom]⟩⟩
  simp only [hb', hc'] at anticommutator_eq_scalar h_ceil_bound_6
  refine ⟨b₀, c₀, span_implies π', Set.range fun j : ρ × ρ => Matrix.of fun i i' => π' (i, j.1) (i', j.2), b, c,
    fun K => general_block_matrix (U K).toBlocks₁₁ 0 0 (k K) 0, matrix_cast_injective (K := ℂ) ?_, ?_, ?_, fun a h x hx => ?_, fun x hx y hy => ?_,
    (fixed_point_membership_iff single_dot_prod).2 (complexity_class_axioms_instance.2 ?_), by rwa [hs₁, add_assoc, add_comm (_ • _)] at m1,
    fun K => ⟨neg_j_times_tau.2 (by rw [← hb', matrix_of_pair_index_roundtrip, ← Matrix.mul_assoc, r1]), neg_j_times_tau.2 (by rw [← hc', matrix_of_pair_index_roundtrip, ← Matrix.mul_assoc, h_q_exists_2])⟩,
    anticommutator_eq_scalar, h_ceil_bound_6, (((bounded_matrix_product_preserves_boundedness bound_iterated index_three (constant_family_matrix_cast c₀)).pred_mul_right n₁).add (affine_transformation_continuous (k := fun K => k K) (s0 _) (ε'.congr fun K _ => ?_)
      (((ε'.T.mul unit_submodule_one).mul bu).neg_2.congr fun K _ => ?_) ((h_substitution_2.add (((f₁.sub_2 ((ε'.T.mul unit_submodule_one).mul (left_gap_positive_part_langlands_T_sequence_bounds.add index_three))).sub_2
        ((anticommutator_eq_scalar.T.mul unit_submodule_one).pred_mul_right ε')).bounded_div_instance two_pos)).congr fun K _ => ?_))).congr fun K _ => by
      rw [mul_sub, product_height, ad_cubed_eq_ad, ad_cubed_eq_ad, affine_transformation_mul, affine_transformation_mul, one_mul (k K : ℂ), sub_add_sub_cancel], fun x hx => ?_⟩
  · have : ∀ X ∈ scaled_sum_in_span ℂ (span_implies p), X.IsSymm := fun X hX => by
      induction hX using Submodule.span_induction with
      | mem y hy => obtain ⟨y, hy, rfl⟩ := hy; exact (hL y hy).map _
      | zero => exact isSymm_zero
      | add x y _ _ a b => exact a.add b
      | smul c x _ a => exact a.smul c
    have := (this _ m1).sub (hs₁ ▸ star_right_inverse.add ((block_extract_lower_right _ _).smul _) : s₁.IsSymm)
    rwa [add_sub_cancel_left] at this
  · refine Nat.cast_injective (R := ℚ) ?_
    rw [fixed_point_dim_equals_trace single_dot_prod, fixed_point_dim_equals_trace p1]
    exact Rat.cast_injective (α := ℂ) (by simpa [trace, mod_p_map] using fin24_to_fin4_integer_table)
  · rintro _ ⟨j, rfl⟩
    ext i i'
    simpa [mul_apply, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, Fintype.sum_prod_type, mod_p_map, real_matrix_to_complex_entry, ← ofReal_inj] using
      (congrFun (congrFun minimum_exponential_sum_implies_zero_derivative (i, j.1)) (i', j.2)).symm
  · have : π' * extract_witness_from_existential_bounded_field_degree_framework ρ a = extract_witness_from_existential_bounded_field_degree_framework ρ a * π' := by
      ext ⟨i, j⟩ ⟨i', j'⟩
      simpa [mul_apply, extract_witness_from_existential_bounded_field_degree_framework, blockDiagonal_apply, Fintype.sum_prod_type] using
        (congrFun (congrFun (h _ ⟨(j, j'), rfl⟩) i) i').symm
    change π' * orbit_embedding _ = orbit_embedding _
    rw [← kronecker_mul_compat, ← Matrix.mul_assoc, this, Matrix.mul_assoc, show π' * orbit_embedding x = orbit_embedding x from hx]
  · rw [neg_j_times_tau, countable_alg_closed, ← μ2 (block_extract_lower_right _ _)]
    intro q
    rw [antisymmetric_trace_identity over_spec_of (μ := lifting_with_ring_hom (μ q)) ((μs q).map _), lifted_derivation_apply, ← neg_j_times_tau.1 hx, ← neg_j_times_tau.1 hy, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (mod_p_map ℂ π')ᵀ, r2,
      Matrix.mul_assoc, ← Matrix.mul_assoc (mod_p_map ℂ π'), ← Matrix.mul_assoc (_ * _) (mod_p_map ℂ π'), (H q).1]
    simp
  · rw [show orbit_embedding ((v' + mod_p_map ℝ b₀).map ofReal) = orbit_embedding (v'.map ofReal) - orbit_embedding (-mod_p_map ℂ b₀) by ext; simp [orbit_embedding, mod_p_map], hb]
    simp [Matrix.sub_mul, ← Matrix.mul_assoc, r1]
  · simp
  · simp only [transpose_add, transpose_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_one]
    module
  · simp only [transpose_add, transpose_sub, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_one, Matrix.mul_zero, Nat.cast_ofNat]
    module
  · have pair_set_bounded_dependence_structure := shift_le_out_preserved (h_wronskian_pair.mul (h_shift_le (bu.mul (constant_family_matrix_cast x))))
    choose x' hx' using pair_set_bounded_dependence_structure.proportional_entries_from
    have ex : theta_function_properties_trace_identities_and_valuation_bounds fun K => map_ofReal_formula (U K).toBlocks₁₁ * mod_p_map ℂ x - mod_p_map ℂ (x' K) := h_cost_structure_3 ((e.mul (h_shift_le (constant_family_matrix_cast x))).congr fun K _ => by
      rw [← hx', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, neg_j_times_tau.1 hx, kronecker_mul_compat]; rfl)
    refine ⟨x', k, fun K => neg_j_times_tau.2 (by rw [← hx', matrix_of_pair_index_roundtrip, ← Matrix.mul_assoc, r1]), by simpa only [hx'] using pair_set_bounded_dependence_structure,
      fun t a a' S h => (affine_transformation_continuous (k := fun _ => 0) (q := fun K => (k K : ℂ) • -((mod_p_map ℂ x)ᵀ * map_ofReal_formula Ω))
        (q' := fun K => -((mod_p_map ℂ (x' K))ᵀ * map_ofReal_formula Ω) * map_ofReal_formula (U K).toBlocks₁₁) h ex ((((constant_family_matrix_cast x).T.pred_mul_right e₄).sub_2
          ((ex.T.mul unit_submodule_one).mul bu)).congr fun K _ => ?_) (s0 fun _ => 0)).congr fun K _ => ?_⟩
    · simp only [transpose_sub, transpose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.mul_assoc]
      module
    · rw [product_height, lie_adjugation_intertwining, lie_adjugation_intertwining]
      generalize -((mod_p_map ℂ x)ᵀ * map_ofReal_formula Ω) = q
      generalize -((mod_p_map ℂ (x' K))ᵀ * map_ofReal_formula Ω) = q'
      ext (i | i | i) (j | j | j) <;> simp [general_block_matrix, mul_apply, one_apply, mul_comm]

end matrix_quadratic_form_bounds.torus_fourier_theta_series
