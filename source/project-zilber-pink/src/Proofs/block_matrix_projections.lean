import Proofs.bounded_integer_lifts
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace theta_series_lie_algebra.pade_approximation_main
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [Field R]
theorem fromBlocks_decomp (a : matrix_over g R) (v : is_product_function g r R) (v' : Matrix (Fin r) (fin_g_coproduct g) R) (S c d : neighborhood_structure r R) (x y) :
    fromBlocks_2 a v v' S c d (g_inverse_lipschitz g r x) (g_inverse_lipschitz g r y) = fromBlocks a (fromCols 0 v) (fromRows v' 0) (fromBlocks c S 0 d) x y := by
  simp only [fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
def submatrix_linear_map_bounded_integer_lifts_and_rational_submodules_3 (R : Type) [CommRing R] {m n m' n' : Type} (e : m' → m) (f : n' → n) : Matrix m n R →ₗ[R] Matrix m' n' R where
  toFun A := A.submatrix e f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
abbrev coefficient_with_base (R : Type) [CommRing R] : matrix_over (g + r) R →ₗ[R] matrix_over g R := submatrix_linear_map_bounded_integer_lifts_and_rational_submodules_3 R (fun i => g_inverse_lipschitz g r (.inl i)) fun i => g_inverse_lipschitz g r (.inl i)
abbrev modular_pair_from_lifted_values (R : Type) [CommRing R] : matrix_over (g + r) R →ₗ[R] is_product_function g r R :=
  submatrix_linear_map_bounded_integer_lifts_and_rational_submodules_3 R (fun i => g_inverse_lipschitz g r (.inl i)) fun j => g_inverse_lipschitz g r (.inr (.inr j))
abbrev right_block_submatrix (R : Type) [CommRing R] : matrix_over (g + r) R →ₗ[R] neighborhood_structure r R :=
  submatrix_linear_map_bounded_integer_lifts_and_rational_submodules_3 R (fun i => g_inverse_lipschitz g r (.inr (.inl i))) fun j => g_inverse_lipschitz g r (.inr (.inr j))
variable (c c' : R) (a a' : matrix_over g R) (v v' : is_product_function g r R) (S S' : neighborhood_structure r R)
theorem top_left_block_of_block_matrix : coefficient_with_base R (submodule_of_sub c a v S) = a := Matrix.ext fun _ _ => fromBlocks_decomp ..
theorem top_right_block_of_block_matrix : modular_pair_from_lifted_values R (submodule_of_sub c a v S) = v := Matrix.ext fun _ _ => fromBlocks_decomp ..
theorem bottom_right_block_of_block_matrix : right_block_submatrix R (submodule_of_sub c a v S) = S := Matrix.ext fun _ _ => fromBlocks_decomp ..
theorem diagonal_entry_of_block_matrix (j : Fin r) : submodule_of_sub c a v S (g_inverse_lipschitz g r (.inr (.inr j))) (g_inverse_lipschitz g r (.inr (.inr j))) = c :=
  (fromBlocks_decomp ..).trans (by simp)
def bilinear_form_from_column (R : Type) [Field R] : is_product_function g r R →ₗ[R] is_product_function g r R →ₗ[R] neighborhood_structure r R := LinearMap.mk₂ R make_tuple
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
  (fun a b c => by simp only [make_tuple, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun a b c => by simp only [make_tuple, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_sub])
theorem bilinear_map_equality : make_tuple v v' = bilinear_form_from_column R v v' := rfl
theorem antisymmetric_symmetric_maps_and_von_mangoldt_structure : make_tuple v v' = -make_tuple v' v := (neg_sub _ _).symm
theorem bracket_self_zero_bounded_integer_lifts_and_rational_submodules : bilinear_form_from_column R v v = 0 := sub_self _
theorem bracket_right_zero : make_tuple v 0 = 0 := (bilinear_form_from_column R v).map_zero
theorem bracket_left_zero : make_tuple 0 v = 0 := by rw [antisymmetric_symmetric_maps_and_von_mangoldt_structure, bracket_right_zero, neg_zero]
theorem zero_is_central : anti_commutes_with_J (0 : matrix_over g R) := by simp [anti_commutes_with_J]
variable (m1 : seminorm_axioms)
include m1
theorem tuple_eq_iff : submodule_of_sub c a v S = submodule_of_sub c' a' v' S' ↔ (r = 0 ∨ c = c') ∧ a = a' ∧ v = v' ∧ S = S' :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.1
theorem tuple_add : submodule_of_sub c a v S + submodule_of_sub c' a' v' S' = submodule_of_sub (c + c') (a + a') (v + v') (S + S') := by
  simpa only [one_smul, one_mul] using ((m1 g r).1 R c c' 1 a a' v v' S S').1
theorem tuple_sub : submodule_of_sub c a v S - submodule_of_sub c' a' v' S' = submodule_of_sub (c - c') (a - a') (v - v') (S - S') := by
  simpa only [neg_smul, one_smul, neg_mul, one_mul, ← sub_eq_add_neg] using ((m1 g r).1 R c c' (-1) a a' v v' S S').1
theorem mk_zero_x : submodule_of_sub (0 : R) 0 (0 : is_product_function g r R) 0 = 0 := by
  simpa only [sub_self] using (tuple_sub (0 : R) 0 0 0 (0 : is_product_function g r R) 0 0 0 m1).symm
theorem tuple_smul : c' • submodule_of_sub c a v S = submodule_of_sub (c' * c) (c' • a) (c' • v) (c' • S) := by
  simpa only [zero_add, mk_zero_x m1] using ((m1 g r).1 R 0 c c' 0 a 0 v 0 S).1
theorem bracket_is_symmetric : (make_tuple v v').IsSymm := ((m1 g r).1 R 0 0 0 0 0 v v' 0 0).2.2.2.1
variable {a a'} in
theorem bracket_formula (h : anti_commutes_with_J a) (h' : anti_commutes_with_J a') : ⁅submodule_of_sub c a v S, submodule_of_sub c' a' v' S'⁆ =
    submodule_of_sub 0 (a * a' - a' * a) (a * v' - a' * v + c' • v - c • v') (make_tuple v v' + (2 * c') • S - (2 * c) • S') :=
  ((m1 g r).1 R c c' 0 a a' v v' S S').2.2.2.2 h h'
def tuple_to_linear_map (R : Type) [Field R] (m1 : seminorm_axioms) : (R × matrix_over g R × is_product_function g r R × neighborhood_structure r R) →ₗ[R] matrix_over (g + r) R where
  toFun x := submodule_of_sub x.1 x.2.1 x.2.2.1 x.2.2.2
  map_add' _ _ := (tuple_add _ _ _ _ _ _ _ _ m1).symm
  map_smul' _ _ := (tuple_smul _ _ _ _ _ m1).symm
end

section
variable {G : ℕ} {α β : matrix_over G ℚ} {𝔩 𝔪 𝔫 : Lie G}
theorem conj_map_commutator (h : IsUnit α.det) (A B : matrix_over G ℚ) : α * ⁅A, B⁆ * α⁻¹ = ⁅α * A * α⁻¹, α * B * α⁻¹⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ h]
theorem conjugation_involutive_bounded_integer_lifts_and_rational_submodules (h : IsUnit α.det) (A : matrix_over G ℚ) : α * (α⁻¹ * A * α) * α⁻¹ = A := by
  rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ h, mul_nonsing_inv_cancel_left _ _ h]
def intersection_of_conjugated_subalgebras (α : matrix_over G ℚ) : matrix_over G ℚ →ₗ[ℚ] matrix_over G ℚ := LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α
theorem exists_equivariant_conjugate (h : IsUnit α.det) (𝔪 : Lie G) : ∃ 𝔩, compatible_data α 𝔩 𝔪 :=
  ⟨⟨𝔪.toSubmodule.comap (intersection_of_conjugated_subalgebras α), fun {x y} hx hy => 
    Set.mem_of_eq_of_mem (s := (𝔪 : Set _)) (conj_map_commutator h x y) (𝔪.lie_mem hx hy)⟩,
    fun _ => Iff.rfl⟩
theorem divisibility_symmetry (h : IsUnit α.det) (c : compatible_data α 𝔩 𝔪) : compatible_data α⁻¹ 𝔪 𝔩 := fun A => by
  rw [c, nonsing_inv_nonsing_inv _ h, conjugation_involutive_bounded_integer_lifts_and_rational_submodules h]
theorem lie_correspondence_total (h : IsUnit α.det) (𝔩 : Lie G) : ∃ 𝔪, compatible_data α 𝔩 𝔪 :=
  (exists_equivariant_conjugate (isUnit_nonsing_inv_det _ h) 𝔩).imp fun _ c => nonsing_inv_nonsing_inv _ h ▸ divisibility_symmetry (isUnit_nonsing_inv_det _ h) c
theorem lie_correspondence_transitive (c : compatible_data α 𝔩 𝔪) (c' : compatible_data β 𝔪 𝔫) : compatible_data (β * α) 𝔩 𝔫 := fun A => by
  rw [c, c', Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
theorem normalizer_interaction (h : IsUnit α.det) (c : compatible_data α 𝔩 𝔪) : compatible_data α 𝔩.normalizer 𝔪.normalizer := fun A => by
  simp only [LieSubalgebra.mem_normalizer_iff]
  refine ⟨fun hA B hB => ?_, fun hA B hB => ?_⟩
  · rw [← conjugation_involutive_bounded_integer_lifts_and_rational_submodules h B, ← conj_map_commutator h, ← c]
    exact hA _ ((c _).2 (by rwa [conjugation_involutive_bounded_integer_lifts_and_rational_submodules h]))
  · rw [c, conj_map_commutator h]
    exact hA _ ((c _).1 hB)
theorem lie_correspondence_preserves_order {coset_elem h_move_result : Lie G} (h : IsUnit α.det) (c : compatible_data α 𝔩 𝔪) (c' : compatible_data α coset_elem h_move_result) : 𝔩 ≤ coset_elem ↔ 𝔪 ≤ h_move_result :=
  ⟨fun hl B hB => by
    rw [← conjugation_involutive_bounded_integer_lifts_and_rational_submodules h B] at hB ⊢
    exact (c' _).1 (hl ((c _).2 hB)), fun hm A hA => (c' _).2 (hm ((c _).1 hA))⟩
theorem norm_inv_unit (γ : multiplicative_submultiplicative G) : (omega_is_good γ.1)⁻¹ = omega_is_good γ⁻¹.1 := Matrix.inv_eq_right_inv (by
  refine (determinant_mul_bounded_integer_lifts_and_rational_submodules ℚ _ _).symm.trans ?_
  rw [← Submonoid.coe_mul, mul_inv_cancel]
  exact Matrix.map_one _ Int.cast_zero Int.cast_one)
end
theorem positive_definite_implies_invertible_det {α : matrix_over (g + r) ℚ} (h : stabilizes_low_vectors α) : IsUnit α.det := SymplecticGroup.symplectic_det h.1

variable (m1 : seminorm_axioms) {𝔨 𝔪 : Lie (g + r)} {c : ℚ} {a : matrix_over g ℚ} {v : is_product_function g r ℚ} {S : neighborhood_structure r ℚ}
include m1
theorem iff_decomposition {A : matrix_over (g + r) ℚ} : is_block_upper_triangular A ↔ ∃ c a v S, anti_commutes_with_J a ∧ S.IsSymm ∧ A = submodule_of_sub c a v S :=
  ⟨fun ⟨h, c, hc⟩ => ⟨-c, ((m1 g r).2.1 ℚ A (-c)).1 ⟨h, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => (((m1 g r).2.1 ℚ A c).2 h).imp_right fun h => ⟨_, h⟩⟩
theorem exists_decomposition_symm (h : is_block_upper_triangular (submodule_of_sub c a v S)) : anti_commutes_with_J a ∧ S.IsSymm := by
  obtain ⟨c', a', v', S', h1, h2, e⟩ := (iff_decomposition m1).1 h
  obtain ⟨-, rfl, -, rfl⟩ := (tuple_eq_iff _ _ _ _ _ _ _ _ m1).1 e
  exact ⟨h1, h2⟩
theorem vector_component_membership : v ∈ poly_q_is 𝔨 ↔ submodule_of_sub 0 0 v 0 ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (tuple_to_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem symmetric_component_membership : S ∈ p_ne_two_jet_integral_uniqueness 𝔨 ↔ submodule_of_sub 0 0 0 S ∈ 𝔨 := ⟨fun h => Submodule.span_le (p := 𝔨.toSubmodule.comap
  (tuple_to_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _)) |>.2 (fun _ h => h) h, fun h => Submodule.subset_span h⟩
theorem diagonal_component_membership (hp : ∀ A ∈ 𝔨, is_block_upper_triangular A) : a ∈ zeta_eval_pair 𝔨 ↔ submodule_of_sub 0 a 0 0 ∈ 𝔨 := ⟨fun h => (LieSubalgebra.lieSpan_le
  (K := ⟨𝔨.toSubmodule.comap (tuple_to_linear_map ℚ m1 ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _), fun {x y} hx hy => by
    have h1 : ⁅submodule_of_sub 0 x 0 0, submodule_of_sub 0 y 0 0⁆ ∈ 𝔨 := 𝔨.lie_mem hx hy
    rw [bracket_formula _ _ _ _ _ _ m1 (exists_decomposition_symm m1 (hp (submodule_of_sub 0 x 0 0) hx)).1 (exists_decomposition_symm m1 (hp (submodule_of_sub 0 y 0 0) hy)).1] at h1
    simp only [Matrix.mul_zero, smul_zero, sub_zero, add_zero, bracket_right_zero] at h1
    exact h1⟩)).2 (fun _ h => h) h, fun h => LieSubalgebra.subset_lieSpan h⟩
theorem adjusted_value (hp : ∀ A ∈ 𝔨, is_block_upper_triangular A) (hw : central_element g r ∈ 𝔨.normalizer) (h : submodule_of_sub c a v S ∈ 𝔨) :
    submodule_of_sub c a 0 0 ∈ 𝔨 ∧ v ∈ poly_q_is 𝔨 ∧ S ∈ p_ne_two_jet_integral_uniqueness 𝔨 := by
  have key : ∀ c a v S, submodule_of_sub c a v S ∈ 𝔨 → submodule_of_sub 0 0 v ((2 : ℚ) • S) ∈ 𝔨 := fun c a v S h => by
    have h1 := (𝔨.mem_normalizer_iff' _).1 hw _ h
    rw [central_element, bracket_formula _ _ _ _ _ _ m1 (exists_decomposition_symm m1 (hp _ h)).1 zero_is_central] at h1
    simpa only [Matrix.mul_zero, Matrix.zero_mul, smul_zero, sub_zero, zero_add, bracket_right_zero, one_smul, mul_one] using h1
  have h1 := key _ _ _ _ h
  have h2 := 𝔨.sub_mem (key _ _ _ _ h1) h1
  rw [tuple_sub _ _ _ _ _ _ _ _ m1, two_smul ℚ (_ • S), add_sub_cancel_right, sub_self, sub_self, sub_self] at h2
  have h3 := 𝔨.sub_mem h1 h2
  rw [tuple_sub _ _ _ _ _ _ _ _ m1, sub_self, sub_self, sub_self, sub_zero] at h3
  have h4 := (Submodule.smul_mem_iff _ two_ne_zero).1 ((symmetric_component_membership m1).2 h2)
  have h5 := 𝔨.sub_mem (𝔨.sub_mem h h3) ((symmetric_component_membership m1).1 h4)
  simp only [tuple_sub _ _ _ _ _ _ _ _ m1, sub_self, sub_zero] at h5
  exact ⟨h5, (vector_component_membership m1).2 h3, h4⟩
theorem element_in_set_under_condition (h : submodule_of_sub c a 0 0 ∈ 𝔨) (boolean_component_weight : v ∈ poly_q_is 𝔨) (hS : S ∈ p_ne_two_jet_integral_uniqueness 𝔨) : submodule_of_sub c a v S ∈ 𝔨 := by
  simpa only [tuple_add _ _ _ _ _ _ _ _ m1, add_zero, zero_add] using
    𝔨.add_mem (𝔨.add_mem h ((vector_component_membership m1).1 boolean_component_weight)) ((symmetric_component_membership m1).1 hS)
def block_submodule_construction (p : Submodule ℚ ℚ) (q : Submodule ℚ (matrix_over g ℚ)) (s : Submodule ℚ (is_product_function g r ℚ)) : Submodule ℚ (matrix_over (g + r) ℚ) :=
  (p.prod (q.prod (s.prod ⊤))).map (tuple_to_linear_map ℚ m1)
theorem mem_affine_group_iff_exists_triple {p q s} {A : matrix_over (g + r) ℚ} : A ∈ block_submodule_construction m1 p q s ↔ ∃ c ∈ p, ∃ a ∈ q, ∃ v ∈ s, ∃ S, submodule_of_sub c a v S = A :=
  ⟨fun ⟨x, h, e⟩ => ⟨_, h.1, _, h.2.1, _, h.2.2.1, _, e⟩,
    fun ⟨c, h1, a, h2, v, h3, S, e⟩ => ⟨(c, a, v, S), ⟨h1, h2, h3, trivial⟩, e⟩⟩

variable (double_poly_map : symplectic_embedding_axioms) {γ : matrix_over g ℚ} (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_product_function g r ℚ) {s : neighborhood_structure r ℚ} (hs : s.IsSymm)
include double_poly_map hγ hs
omit m1 in
theorem block_matrix_property : stabilizes_low_vectors (six_zero_instance γ b s) := (((double_poly_map g r).1 ℚ).1 _).2 ⟨γ, hγ, b, s, hs, rfl⟩
omit m1 in
theorem conjugation_transform_law (c : ℚ) (ha : anti_commutes_with_J a) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) : six_zero_instance γ b s * submodule_of_sub c a v S * (six_zero_instance γ b s)⁻¹ =
    submodule_of_sub c (γ * a * γ⁻¹) (γ * v - γ * a * γ⁻¹ * b + c • b)
      (S + make_tuple b (γ * v) - (2 : ℚ)⁻¹ • make_tuple b (γ * a * γ⁻¹ * b) + (2 * c) • s) := by
  rw [(((double_poly_map g r).1 ℚ).2.2 γ hγ b s).2.2 c a v S ha, mul_nonsing_inv_cancel_right _ _ (positive_definite_implies_invertible_det (block_matrix_property double_poly_map hγ b hs))]
omit m1 in
theorem conjugation_formula_zero_a (c : ℚ) (v : is_product_function g r ℚ) (S : neighborhood_structure r ℚ) : six_zero_instance γ b s * submodule_of_sub c 0 v S * (six_zero_instance γ b s)⁻¹ =
    submodule_of_sub c 0 (γ * v + c • b) (S + make_tuple b (γ * v) + (2 * c) • s) := by
  simp only [conjugation_transform_law double_poly_map hγ b hs c zero_is_central, Matrix.mul_zero, Matrix.zero_mul, sub_zero, bracket_right_zero, smul_zero]
theorem conjugate_sandwich_eq_id (hp : ∀ A ∈ 𝔨, is_block_upper_triangular A) (matrix_conjugate : compatible_data (six_zero_instance γ b s) 𝔨 𝔪) (h : submodule_of_sub c a v S ∈ 𝔪) : ∃ v' S',
    submodule_of_sub c (γ⁻¹ * a * γ) v' S' ∈ 𝔨 ∧ submodule_of_sub c (γ⁻¹ * a * γ) v' S' = (six_zero_instance γ b s)⁻¹ * submodule_of_sub c a v S * six_zero_instance γ b s ∧
      (c = 0 → a = 0 → v' = γ⁻¹ * v ∧ (v = 0 → S' = S)) := by
  have hu := positive_definite_implies_invertible_det (block_matrix_property double_poly_map hγ b hs)
  have hu' := SymplecticGroup.symplectic_det hγ
  have h1 := (matrix_conjugate ((six_zero_instance γ b s)⁻¹ * submodule_of_sub c a v S * six_zero_instance γ b s)).2 (by rwa [conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu])
  obtain ⟨c', a', v', S', h2, -, e⟩ := (iff_decomposition m1).1 (hp _ h1)
  have e1 := conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu (submodule_of_sub c a v S)
  rw [e, conjugation_transform_law double_poly_map hγ b hs c' h2] at e1
  have e2 : submodule_of_sub c' a' v' S' = submodule_of_sub c a' v' S' :=
    (tuple_eq_iff _ _ _ _ _ _ _ _ m1).2 ⟨((tuple_eq_iff _ _ _ _ _ _ _ _ m1).1 e1).1, rfl, rfl, rfl⟩
  have g_inverse_lipschitz := conjugation_involutive_bounded_integer_lifts_and_rational_submodules hu (submodule_of_sub c a v S)
  rw [e, e2, conjugation_transform_law double_poly_map hγ b hs c h2, tuple_eq_iff _ _ _ _ _ _ _ _ m1] at g_inverse_lipschitz
  obtain ⟨-, a1, a2, a3⟩ := g_inverse_lipschitz
  have a_le_t_minus_invR_times_J_with_Q : γ⁻¹ * a * γ = a' := by
    rw [← a1, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu', nonsing_inv_mul_cancel_left _ _ hu']
  rw [a_le_t_minus_invR_times_J_with_Q]
  refine ⟨v', S', e2 ▸ e ▸ h1, (e.trans e2).symm, ?_⟩
  rintro rfl rfl
  simp only [a1, Matrix.zero_mul, sub_zero, zero_smul, add_zero, bracket_right_zero, smul_zero, mul_zero] at a2 a3
  refine ⟨by rw [← a2, nonsing_inv_mul_cancel_left _ _ hu'], fun h0 => ?_⟩
  rwa [a2, h0, bracket_right_zero, add_zero] at a3

end theta_series_lie_algebra.pade_approximation_main
