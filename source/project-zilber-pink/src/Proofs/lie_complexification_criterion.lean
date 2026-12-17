import Proofs.axiom_bundle_chains
import Proofs.rational_matrix_extend_scalars

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.gram_matrix_determinant
open Matrix Complex matrix_quadratic_form_bounds Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem mem_extension_iff_map {m n : Type} [Fintype m] [Fintype n] {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} :
    Y ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ U ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ U := analytic_coordinate_subalgebra.generator_in_span_modular_pair_constructions
theorem lie_complex_extension_criterion {G : ℕ} {𝔩 : Lie G} {Y : matrix_over G ℂ} : Y ∈ theta_series_lie_algebra.cons_bit 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 :=
  mem_extension_iff_map (U := 𝔩.toSubmodule)
theorem linear_map_mul_left {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrix_over G ℚ) (Y : matrix_over G ℂ) : (theta_series_lie_algebra.toC A * Y).map l = A * Y.map l :=
  analytic_coordinate_subalgebra.map_rational_matrix_mul l A Y
theorem linear_map_mul_right {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrix_over G ℚ) (Y : matrix_over G ℂ) : (Y * theta_series_lie_algebra.toC A).map l = Y.map l * A :=
  analytic_coordinate_subalgebra.map_f_mul_rational_matrix l Y A
theorem commutator_complex_map_gives_lie_bracket {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) (A : matrix_over G ℚ) (Y : matrix_over G ℂ) :
    (Y * theta_series_lie_algebra.toC A - theta_series_lie_algebra.toC A * Y).map l = ⁅Y.map l, A⁆ := by
  rw [Ring.lie_def, ← linear_map_mul_left, ← linear_map_mul_right]
  ext; simp
theorem map_j_ideal {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin G) R).map f = J (Fin G) S := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite f]
theorem antisymmetric_map {G : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {A : matrix_over G R} (h : anti_commutes_with_J A) :
    anti_commutes_with_J (A.map f) := by
  have := congrArg (fun B : matrix_over G R => B.map f) h
  simp only [Matrix.map_add f (map_add f), Matrix.map_mul, map_j_ideal, Matrix.map_zero f (map_zero f), transpose_map] at this
  exact this
theorem property_preserved_under_linear_map {G : ℕ} (l : ℂ →ₗ[ℚ] ℚ) {Y : matrix_over G ℂ} (h : anti_commutes_with_J Y) : anti_commutes_with_J (Y.map l) := by
  have e : J (Fin G) ℂ = theta_series_lie_algebra.toC (J (Fin G) ℚ) := (map_j_ideal (Rat.castHom ℂ)).symm
  have := congrArg (fun B : matrix_over G ℂ => B.map l) h
  simp only [Matrix.map_add l (map_add l), e, linear_map_mul_left, linear_map_mul_right, Matrix.map_zero l (map_zero l), transpose_map] at this
  exact this

def theta_proportionality (g r : ℕ) : Lie (g + r) where
  carrier := {A | is_block_upper_triangular A}
  zero_mem' := ⟨by simp [anti_commutes_with_J], 0, by simp⟩
  add_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, c + d, fun j => by rw [add_mulVec, hc, hd, add_smul]⟩
    unfold anti_commutes_with_J at *
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, add_add_add_comm, a, b, add_zero]
  smul_mem' := by
    rintro t A ⟨a, c, hc⟩
    refine ⟨?_, t * c, fun j => by rw [smul_mulVec, hc, smul_smul]⟩
    unfold anti_commutes_with_J at *
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, a, smul_zero]
  lie_mem' := by
    rintro A B ⟨a, c, hc⟩ ⟨b, d, hd⟩
    refine ⟨?_, 0, fun j => ?_⟩
    · unfold anti_commutes_with_J at *
      have a' := eq_neg_of_add_eq_zero_left a
      have b' := eq_neg_of_add_eq_zero_left b
      rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul, mul_assoc, mul_assoc, a', b', mul_neg,
        mul_neg, ← mul_assoc, ← mul_assoc, a', b']
      noncomm_ring
    · rw [Ring.lie_def, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hc, hd, mulVec_smul, mulVec_smul, hc, hd,
        smul_comm, sub_self, zero_smul]

theorem zero_block_decomposition {R : Type} [Field R] (S : neighborhood_structure r R) : submodule_of_sub (0 : R) 0 (0 : is_product_function g r R) S =
    fromBlocks 0 (reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 0 0 S)) 0 0 := by
  ext i j
  obtain ⟨x, rfl⟩ := (g_inverse_lipschitz g r).surjective i
  obtain ⟨y, rfl⟩ := (g_inverse_lipschitz g r).surjective j
  simp only [submodule_of_sub, fromBlocks_2, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases x with (x | x) | (x | x) <;> rcases y with (y | y) | (y | y) <;> simp [g_inverse_lipschitz]
theorem map_ring_hom_special_eigenspace_transform_2 {R R' : Type} [Field R] [Field R'] (f : R → R') (h : f 0 = 0) (S : neighborhood_structure r R) :
    (submodule_of_sub (0 : R) 0 (0 : is_product_function g r R) S).map f = submodule_of_sub (0 : R') 0 (0 : is_product_function g r R') (S.map f) := by
  rw [zero_block_decomposition, zero_block_decomposition]
  simp only [fromBlocks_map, reindex_apply, ← submatrix_map, Matrix.map_zero f h]

theorem eval_up_int {G : ℕ} (T S : triplet_structure G) : tau_matrix T * (fromBlocks 0 S 0 0 : matrix_over G ℂ) * extract_row_from_torus T = S := by
  simp [tau_matrix, extract_row_from_torus, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
theorem symmetry_preserved_under_map {G : ℕ} {T : triplet_structure G} (hT : T.IsSymm) {A : matrix_over G ℂ} (h : anti_commutes_with_J A) : (tau_matrix T * A * extract_row_from_torus T).IsSymm := by
  have e : tau_matrix T = (extract_row_from_torus T)ᵀ * J (Fin G) ℂ := by
    simp [tau_matrix, extract_row_from_torus, J, transpose_fromRows, fromCols_mul_fromBlocks, hT.eq]
  have a' : Aᵀ * J (Fin G) ℂ = -(J (Fin G) ℂ * A) := eq_neg_of_add_eq_zero_left h
  unfold Matrix.IsSymm
  rw [e, transpose_mul, transpose_mul, transpose_mul, transpose_transpose, J_transpose, ← Matrix.mul_assoc Aᵀ,
    Matrix.mul_neg, a', neg_neg]
  simp only [Matrix.mul_assoc]
def symmetric_matrices_submodule (G : ℕ) : Submodule ℚ (Matrix (Fin G) (Fin G) ℚ) where
  carrier := {S | S.IsSymm}
  zero_mem' := isSymm_zero
  add_mem' a b := a.add b
  smul_mem' c _ a := a.smul c
def block_embedding_linear_map_theta_series_lie_algebra (g r : ℕ) : triplet_structure r →ₗ[ℂ] triplet_structure (g + r) where
  toFun := corner_pair g
  map_add' A B := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [corner_pair]
  map_smul' c A := by
    ext i j
    obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    rcases i with i | i <;> rcases j with j | j <;> simp [corner_pair]

theorem symmetric_matrix_count_formula {T : triplet_structure (g + r)} (hT : T.IsSymm) : product_height (theta_proportionality g r) T = (g + r) * (g + r + 1) / 2 := by
  refine analytic_coordinate_subalgebra.finrank_symmetric_matrices _ _ fun x => ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨A, hA, rfl⟩ := hy
      exact symmetry_preserved_under_map hT (antisymmetric_map (Rat.castHom ℂ) hA.1)
    | zero => exact isSymm_zero
    | add a b _ _ ha hb => exact ha.add hb
    | smul c a _ ha => exact ha.smul c
  · have h' : x ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ (symmetric_matrices_submodule (g + r)) := mem_extension_iff_map.2 fun l => h.map l
    refine Submodule.span_mono ?_ h'
    rintro _ ⟨S, hS, rfl⟩
    refine ⟨fromBlocks 0 S 0 0, ⟨?_, 0, fun j => ?_⟩, ?_⟩
    · have hS' : Sᵀ = S := hS
      simp [anti_commutes_with_J, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add, hS']
    · ext i
      rcases i with i | i <;> simp [low]
    · simp only [theta_series_lie_algebra.toC, fromBlocks_map, Matrix.map_zero _ (Rat.cast_zero (α := ℂ)), eval_up_int]

theorem submodule_finrank_identity (m1 : seminorm_axioms) (𝔲 : Sub r) (T : triplet_structure (g + r)) : product_height (pair_well_formed g 𝔲) T = Module.finrank ℚ 𝔲 := by
  have ev : ∀ S : neighborhood_structure r ℚ, (tau_matrix T * (theta_series_lie_algebra.toC (submodule_of_sub 0 0 (0 : is_product_function g r ℚ) S) : matrix_over (g + r) ℂ) : Matrix (Fin (g + r)) (fin_g_coproduct (g + r)) ℂ) * extract_row_from_torus T =
      block_embedding_linear_map_theta_series_lie_algebra g r (S.map Rat.cast) := fun S => by
    rw [theta_series_lie_algebra.toC, map_ring_hom_special_eigenspace_transform_2 _ Rat.cast_zero, zero_block_decomposition, eval_up_int]; rfl
  have e : (fun A : matrix_over (g + r) ℚ => (tau_matrix T * theta_series_lie_algebra.toC A : Matrix (Fin (g + r)) (fin_g_coproduct (g + r)) ℂ) * extract_row_from_torus T) '' (pair_well_formed g 𝔲 : Set (matrix_over (g + r) ℚ)) =
      block_embedding_linear_map_theta_series_lie_algebra g r '' ((fun A : neighborhood_structure r ℚ => A.map (Rat.cast : ℚ → ℂ)) '' (𝔲 : Set (neighborhood_structure r ℚ))) := by
    ext Y
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, ⟨S, hS, rfl⟩, (ev S).symm⟩
    · rintro ⟨_, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨_, ((m1 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩, ev S⟩
  have hi : Function.Injective (block_embedding_linear_map_theta_series_lie_algebra g r) := fun S S' h => by
    ext i j
    simpa [block_embedding_linear_map_theta_series_lie_algebra, corner_pair] using congrFun (congrFun h (Fin.natAdd g i)) (Fin.natAdd g j)
  rw [product_height, e, Submodule.span_image, ← (Submodule.equivMapOfInjective _ hi _).finrank_eq]
  exact analytic_coordinate_subalgebra.finrank_low_degree_submodule 𝔲
theorem mem_iff_structure_compatibility_and_submodule_decomposition_3 (m1 : seminorm_axioms) (𝔲 : Sub r) (Y : matrix_over (g + r) ℂ) :
    Y ∈ theta_series_lie_algebra.cons_bit (pair_well_formed g 𝔲) ↔ ∃ S ∈ extend_scalars_submodule_theta_series_lie_algebra ℂ 𝔲, Y = submodule_of_sub 0 0 0 S := by
  have lin : ∀ (t : ℂ) (S S' : neighborhood_structure r ℂ), submodule_of_sub 0 0 (0 : is_product_function g r ℂ) S + t • submodule_of_sub 0 0 0 S' = submodule_of_sub 0 0 0 (S + t • S') :=
    fun t S S' => by simpa using ((m1 g r).1 ℂ 0 0 t 0 0 0 0 S S').1
  have z : submodule_of_sub (0 : ℂ) 0 (0 : is_product_function g r ℂ) 0 = 0 := by rw [zero_block_decomposition]; simp
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
      exact ⟨_, Submodule.subset_span ⟨S, hS, rfl⟩, map_ring_hom_special_eigenspace_transform_2 _ Rat.cast_zero S⟩
    | zero => exact ⟨0, zero_mem _, z.symm⟩
    | add a b _ _ ha hb =>
      obtain ⟨S, hS, rfl⟩ := ha
      obtain ⟨S', hS', rfl⟩ := hb
      exact ⟨S + S', add_mem hS hS', by simpa using lin 1 S S'⟩
    | smul c a _ ha =>
      obtain ⟨S, hS, rfl⟩ := ha
      exact ⟨c • S, Submodule.smul_mem _ _ hS, by simpa [z] using lin c 0 S⟩
  · rintro ⟨S, hS, rfl⟩
    exact lie_complex_extension_criterion.2 fun l => ((m1 g r).2.2.1 𝔲 _).2 ⟨_, mem_extension_iff_map.1 hS l, map_ring_hom_special_eigenspace_transform_2 _ (map_zero l) S⟩

theorem mem_sInf_iff_forall_mem {G : ℕ} {𝒮 : Set (Lie G)} {A : matrix_over G ℚ} : A ∈ sInf 𝒮 ↔ ∀ 𝔥 ∈ 𝒮, A ∈ 𝔥 :=
  ⟨fun h _ h' => (sInf_le h' :) h, fun h => (le_sInf fun 𝔥 h' => LieSubalgebra.lieSpan_le.2
    (Set.singleton_subset_iff.2 (h 𝔥 h')) : LieSubalgebra.lieSpan ℚ _ {A} ≤ sInf 𝒮) (LieSubalgebra.subset_lieSpan rfl)⟩

theorem main_result_with_hypotheses_implies_orbit_stabilizer (l1 : inverse_sq_list) (m1 : seminorm_axioms) (ad_J_is_idempotent_cubed : orbit_decomposition_axioms) (galois_division_valuation : complex_conjugation_axioms) : orbit_stabilizer_axioms := by
  intro g r
  have zero_is_symplectic : ∀ T ∈ extended_siegel_domain g r, anti_commutes_with_J (real_cast_bound_at_level (cast_to_complex (delta_i T))) := fun T hT => antisymmetric_map ofRealHom ((l1 g).1 _ hT.2).2.1
  have gp : ∀ T ∈ extended_siegel_domain g r, to_onnf_abbrev T ∈ theta_series_lie_algebra.cons_bit (theta_proportionality g r) := fun T hT => by
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℂ (to_onnf_abbrev T) I).2 ⟨_, _, _, zero_is_symplectic T hT,
      ((((ad_J_is_idempotent_cubed g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)), (galois_division_valuation g r T hT).2.2.1⟩
    refine lie_complex_extension_criterion.2 fun l => ⟨property_preserved_under_linear_map l h1, l (-I), fun j => funext fun a => ?_⟩
    have := congrFun (h2 j) a
    simp only [low, mulVec_single_one, col_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [Matrix.map_apply, this]
    by_cases e : a = .inl (Fin.natAdd g j)
    · subst e; simp
    · simp [e]
  have md' : ∀ 𝔥 : Lie (g + r), ∀ T, T ∈ lie_algebra_compatible_domain 𝔥 ↔ T ∈ extended_siegel_domain g r ∧ to_onnf_abbrev T ∈ theta_series_lie_algebra.cons_bit 𝔥 := fun 𝔥 T =>
    and_congr_right fun hT => ⟨fun ⟨A, h, h'⟩ => ((galois_division_valuation g r T hT).2.1 A).1 h' ▸ h,
      fun h => ⟨_, h, ((galois_division_valuation g r T hT).2.1 _).2 rfl⟩⟩
  have mono : ∀ {𝔩 𝔨 : Lie (g + r)}, 𝔩 ≤ 𝔨 → ∀ {Y}, Y ∈ theta_series_lie_algebra.cons_bit 𝔩 → Y ∈ theta_series_lie_algebra.cons_bit 𝔨 := fun h _ y =>
    lie_complex_extension_criterion.2 fun l => h (lie_complex_extension_criterion.1 y l)
  refine ⟨fun 𝒮 => ?_, ⟨theta_proportionality g r, fun _ => Iff.rfl, fun T hT => ⟨⟨hT, fun _ h => h, gp T hT⟩, ?_, symmetric_matrix_count_formula hT.1⟩⟩,
    fun T hT => ?_⟩
  · ext Y
    simp only [Submodule.mem_iInf, lie_complex_extension_criterion, mem_sInf_iff_forall_mem]
    exact ⟨fun h 𝔥 h' l => h l 𝔥 h', fun h l 𝔥 h' => h 𝔥 h' l⟩
  · exact Set.ext fun T' => ⟨fun h => h.1, fun h => ⟨h, sub_mem (gp T' h) (gp T hT)⟩⟩
  have le : ∀ 𝔥, to_onnf_abbrev T ∈ theta_series_lie_algebra.cons_bit 𝔥 → theta_series_lie_algebra.minimal_sub_object T ≤ 𝔥 := fun 𝔥 h => sInf_le h
  have gl_int_to_matrix_R : to_onnf_abbrev T ∈ theta_series_lie_algebra.cons_bit (theta_series_lie_algebra.minimal_sub_object T) := lie_complex_extension_criterion.2 fun l => mem_sInf_iff_forall_mem.2 fun 𝔥 h => lie_complex_extension_criterion.1 h l
  refine ⟨⟨hT, fun A h => le _ (gp T hT) h, gl_int_to_matrix_R⟩, le, fun 𝔥 h => ⟨⟨hT, h.2.1, fun A hA => lie_complex_extension_criterion.2 fun l => ?_⟩, ?_⟩,
    fun 𝔩 h => ⟨fun n => le _ (lie_complex_extension_criterion.2 fun l => ?_), fun n => ⟨hT, h, fun A hA => lie_complex_extension_criterion.2 fun l => ?_⟩⟩,
    fun 𝔥 h => ⟨𝔥 ⊓ theta_proportionality g r, ⟨hT, fun _ a => a.2, ?_⟩, ?_⟩, fun 𝔲 hu => ?_⟩
  · rw [commutator_complex_map_gives_lie_bracket]; exact 𝔥.lie_mem (lie_complex_extension_criterion.1 h.2.2 l) hA
  · ext T'
    rw [md']
    exact and_congr_right fun _ => ⟨fun a => by simpa using add_mem a h.2.2, fun a => sub_mem a h.2.2⟩
  · exact (𝔩.mem_normalizer_iff _).2 fun A hA => commutator_complex_map_gives_lie_bracket l A _ ▸ lie_complex_extension_criterion.1 (n.2.2 A hA) l
  · rw [commutator_complex_map_gives_lie_bracket]; exact (𝔩.mem_normalizer_iff _).1 (n (lie_complex_extension_criterion.1 gl_int_to_matrix_R l)) A hA
  · exact lie_complex_extension_criterion.2 fun l => ⟨lie_complex_extension_criterion.1 ((md' _ _).1 h).2 l, lie_complex_extension_criterion.1 (gp T hT) l⟩
  · ext T'
    rw [md', md']
    exact and_congr_right fun h' => ⟨mono inf_le_left, fun a => lie_complex_extension_criterion.2 fun l => ⟨lie_complex_extension_criterion.1 a l, lie_complex_extension_criterion.1 (gp T' h') l⟩⟩
  have up : pair_well_formed g 𝔲 ≤ theta_proportionality g r := fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨h1, h2⟩ := ((m1 g r).2.1 ℚ _ 0).2 ⟨0, 0, S, by simp [anti_commutes_with_J], hu S hS, rfl⟩
    exact ⟨h1, _, h2⟩
  have sub : ∀ (a a' : matrix_over g ℂ) (v v' : is_product_function g r ℂ) (S S' : neighborhood_structure r ℂ),
      submodule_of_sub I a v S - submodule_of_sub I a' v' S' = submodule_of_sub 0 (a - a') (v - v') (S - S') := fun a a' v v' S S' => by
    simpa [sub_eq_add_neg] using ((m1 g r).1 ℂ I I (-1) a a' v v' S S').1
  obtain ⟨p1, p2, -, pow_four_le_two_pow⟩ := (ad_J_is_idempotent_cubed g r).1 T hT
  refine ⟨⟨hT, fun A h => sup_le (le _ (gp T hT)) up h, mono le_sup_left gl_int_to_matrix_R⟩, ⟨hT, up, fun A hA => ?_⟩,
    submodule_finrank_identity m1 𝔲 T, Set.ext fun T' => ⟨fun ⟨hT', h⟩ => ?_, ?_⟩⟩
  · obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 𝔲 A).1 hA
    rw [theta_series_lie_algebra.toC, map_ring_hom_special_eigenspace_transform_2 _ Rat.cast_zero, (galois_division_valuation g r T hT).2.2.1,
      ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 (zero_is_symplectic T hT) (by simp [anti_commutes_with_J])]
    exact (mem_iff_structure_compatibility_and_submodule_decomposition_3 m1 𝔲 _).2 ⟨-((2 * I) • S.map Rat.cast),
      neg_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, hS, rfl⟩)), by simp [make_tuple]⟩
  · obtain ⟨S, hS, e⟩ := (mem_iff_structure_compatibility_and_submodule_decomposition_3 m1 𝔲 _).1 h
    rw [(galois_division_valuation g r T hT).2.2.1, (galois_division_valuation g r T' hT').2.2.1, sub, ((m1 g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.1] at e
    obtain ⟨-, e1, e2, g_inverse_lipschitz⟩ := e
    have t1 : delta_i T' = delta_i T := (l1 g).2.1 hT'.2 hT.2 (by
      ext i j
      exact ofReal_injective (congrFun (congrFun (sub_eq_zero.1 e1) i) j))
    have t2 : abs_ev T' = abs_ev T := by
      ext i j
      simpa [real_cast_bound_at_level] using congrArg im (congrFun (congrFun (sub_eq_zero.1 e2) i) j)
    rw [t1, t2, sub_sub_sub_cancel_right, ← smul_sub] at g_inverse_lipschitz
    refine ⟨(2 * I)⁻¹ • S, Submodule.smul_mem _ _ hS, ?_⟩
    rw [pow_four_le_two_pow, ← g_inverse_lipschitz, smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul, add_sub_cancel, ← t1, ← t2]
    exact ((ad_J_is_idempotent_cubed g r).1 T' hT').1.symm
  · rintro ⟨S, hS, rfl⟩
    have hs : S.IsSymm := by
      ext i j
      refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => ?_)
      rw [map_sub]
      exact sub_eq_zero.2 ((hu _ (mem_extension_iff_map.1 hS l)).apply i j)
    obtain ⟨q_bracket_bound, pm_identity, ev_negation_identity, four_arg_typed_product, -⟩ := (ad_J_is_idempotent_cubed g r).2.1 (delta_i T) hT.2 (abs_ev T) _ (p2.add hs)
    rw [← pow_four_le_two_pow] at q_bracket_bound pm_identity ev_negation_identity four_arg_typed_product
    refine ⟨q_bracket_bound, (mem_iff_structure_compatibility_and_submodule_decomposition_3 m1 𝔲 _).2 ⟨(2 * I) • S, Submodule.smul_mem _ _ hS, ?_⟩⟩
    rw [(galois_division_valuation g r T hT).2.2.1, (galois_division_valuation g r _ q_bracket_bound).2.2.1, sub, pm_identity, ev_negation_identity, four_arg_typed_product, sub_self, sub_self, sub_sub_sub_cancel_right,
      ← smul_sub, add_sub_cancel_left]

theorem main_result_chain_implies_orbit_stabilizer : composite_prop_bundle → theta_series_lie_algebra.seminorm_axioms → theta_series_lie_algebra.symplectic_embedding_axioms → theta_series_lie_algebra.orbit_decomposition_axioms → theta_series_lie_algebra.complex_conjugation_axioms → theta_series_lie_algebra.orbit_stabilizer_axioms :=
  fun G m1 _ ad_J_is_idempotent_cubed galois_division_valuation => main_result_with_hypotheses_implies_orbit_stabilizer G.f.complexification_tensor_lift m1 ad_J_is_idempotent_cubed galois_division_valuation

end theta_series_lie_algebra.gram_matrix_determinant
