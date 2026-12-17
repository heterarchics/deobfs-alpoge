import Proofs.lie_algebra_group_action
import Proofs.triangular_lie_ideal

set_option autoImplicit false
noncomputable section
namespace theta_series_lie_algebra.height_bounds_and_theta_series_approximation
open Matrix Complex matrix_quadratic_form_bounds
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

lemma toC_mul_real_matrices {G : ℕ} (A B : matrix_over G ℚ) : theta_series_lie_algebra.toC (A * B) = theta_series_lie_algebra.toC A * theta_series_lie_algebra.toC B := Matrix.map_mul (f := Rat.castHom ℂ)
lemma toC_sub_real_matrices {G : ℕ} (A B : matrix_over G ℚ) : theta_series_lie_algebra.toC (A - B) = theta_series_lie_algebra.toC A - theta_series_lie_algebra.toC B := by ext i j; simp [theta_series_lie_algebra.toC]
lemma complex_span_elements_integral {G : ℕ} {𝔩 : Lie G} (h : ∀ A ∈ 𝔩, anti_commutes_with_J A) {X : matrix_over G ℂ} (hX : X ∈ cons_bit 𝔩) : anti_commutes_with_J X := by
  induction hX using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := congrArg (Rat.castHom ℂ).mapMatrix (h A hA)
    have e : (Rat.castHom ℂ).mapMatrix (J (Fin G) ℚ) = J (Fin G) ℂ := by
      ext (i | i) (j | j) <;> simp [J, Matrix.one_apply, apply_ite]
    rw [map_add, map_mul, map_mul, map_zero, e] at this
    exact this
  | zero => simp [anti_commutes_with_J]
  | add x y _ _ a b => unfold anti_commutes_with_J at *; rw [transpose_add, add_mul, mul_add]; linear_combination (norm := abel) a + b
  | smul c x _ a => unfold anti_commutes_with_J at *; rw [transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, a, smul_zero]

section
variable (l : symplectic_orbit_axioms_bundle)
include l
lemma iff_decomposition {A : matrix_over (g + r) ℚ} : A ∈ LieSubalgebra.lieSpan ℚ _ {A : matrix_over (g + r) ℚ | is_block_upper_triangular A} ↔ is_block_upper_triangular A := by
  obtain ⟨𝔭, h, -⟩ := (l.orbit_stabilizer_axioms_2 g r).2.1
  exact ⟨fun a => (h A).1 (LieSubalgebra.lieSpan_le.2 (fun B b => (h B).2 b) a), fun a => LieSubalgebra.subset_lieSpan a⟩
lemma predicate_on_sup_of_both {𝔩 𝔨 : Lie (g + r)} (a : ∀ A ∈ 𝔩, is_block_upper_triangular A) (b : ∀ A ∈ 𝔨, is_block_upper_triangular A) : ∀ A ∈ 𝔩 ⊔ 𝔨, is_block_upper_triangular A := fun _ h =>
  (iff_decomposition l).1 ((show 𝔩 ⊔ 𝔨 ≤ LieSubalgebra.lieSpan ℚ _ _ from
    sup_le (fun A x => (iff_decomposition l).2 (a A x)) fun A x => (iff_decomposition l).2 (b A x)) h)
lemma projection_decomposition_bound {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.good_sequence_properties (lie_subalgebra_construction 𝔲 T) T ∧ combined_lie_algebra 𝔲 T ≤ lie_subalgebra_construction 𝔲 T :=
  have a := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  have le : combined_lie_algebra 𝔲 T ≤ lie_subalgebra_construction 𝔲 T := le_inf (LieSubalgebra.le_normalizer _) fun A x => (iff_decomposition l).2 (a.2.1 A x)
  ⟨a.up le fun _ x => (iff_decomposition l).1 x.2, le⟩
lemma projection_subset_complement {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T : triplet_structure (g + r)} (hT : T ∈ extended_siegel_domain g r) : theta_series_lie_algebra.shifted_set (lie_subalgebra_construction 𝔲 T) T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T := by
  have a := (((l.orbit_stabilizer_axioms_2 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1
  obtain ⟨b, le⟩ := projection_decomposition_bound l hu hT
  refine ((l.orbit_topology g r _ T (b.top_divides_y0 l)).2.2.2.1 _ (a.top_divides_y0 l)).2.2.2.1.2 ?_
  rw [inf_eq_right.2 le]
  refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
  rintro _ ⟨A, hA, rfl⟩
  have R : to_onnf_abbrev T * extract_row_from_torus T = I • extract_row_from_torus T := (((l.complex_conjugation_axioms_2 g r T hT).2.1 _).2 rfl).1
  have e : tau_matrix T = (extract_row_from_torus T)ᵀ * J (Fin (g + r)) ℂ := by
    rw [extract_row_from_torus, transpose_fromRows, J, fromCols_mul_fromBlocks, hT.1.eq]; simp [tau_matrix]
  have L : tau_matrix T * to_onnf_abbrev T = -(I • tau_matrix T) := by
    rw [e, Matrix.mul_assoc, eq_neg_of_add_eq_zero_right (complex_span_elements_integral (fun A x => (a.2.1 A x).1) a.2.2), Matrix.mul_neg,
      ← Matrix.mul_assoc, ← transpose_mul, R, transpose_smul, Matrix.smul_mul]
  have m : ∀ X ∈ cons_bit (combined_lie_algebra 𝔲 T), tau_matrix T * (theta_series_lie_algebra.toC A * X - X * theta_series_lie_algebra.toC A) * extract_row_from_torus T ∈ idempotent_trace_decomposition (combined_lie_algebra 𝔲 T) T := fun X hX => by
    induction hX using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨B, hB, rfl⟩ := hx
      rw [← toC_mul_real_matrices, ← toC_mul_real_matrices, ← toC_sub_real_matrices]
      exact Submodule.subset_span ⟨_, (LieSubalgebra.mem_normalizer_iff _ A).1 hA.1 B hB, rfl⟩
    | zero => simp
    | add x y _ _ a b =>
      rw [mul_add, add_mul, add_sub_add_comm, Matrix.mul_add, Matrix.add_mul]; exact add_mem a b
    | smul c x _ a =>
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c a
  have := Submodule.smul_mem _ (2 * I)⁻¹ (m _ a.2.2)
  rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, L, Matrix.mul_assoc _ (to_onnf_abbrev T), R, Matrix.mul_smul,
    Matrix.neg_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.smul_mul, sub_neg_eq_add, ← add_smul, ← two_mul, smul_smul,
    inv_mul_cancel₀ (mul_ne_zero two_ne_zero I_ne_zero), one_smul] at this
  exact this
lemma predicate_implies_normalizer (𝔲 : Sub r) {𝔩 : Lie (g + r)} (h : ∀ A ∈ 𝔩, is_block_upper_triangular A) : 𝔩 ≤ (pair_well_formed g 𝔲).normalizer := fun A hA => by
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed, -⟩ := l.seminorm_axioms_2 g r
  obtain ⟨s, c, hc⟩ := h A hA
  obtain ⟨a, v, S, ha, -, rfl⟩ := (double_poly_map ℚ A (-c)).1 ⟨s, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', hS, rfl⟩ := (ad_J_is_idempotent_cubed 𝔲 B).1 hB
  rw [Ring.lie_def, (m1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [anti_commutes_with_J])]
  exact (ad_J_is_idempotent_cubed 𝔲 _).2 ⟨(2 * c) • S', 𝔲.smul_mem _ hS, by simp [make_tuple]⟩
lemma join_preserves_isotropic_and_rank_bound {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {T : triplet_structure (g + r)} {𝔩 : Lie (g + r)} (h : theta_series_lie_algebra.compatible_tau_lie 𝔩 T)
    (s : theta_series_lie_algebra.shifted_set 𝔩 T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T) : theta_series_lie_algebra.compatible_tau_lie (pair_well_formed g 𝔲 ⊔ 𝔩) T ∧ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲 ⊔ 𝔩) T ⊆ theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T ∧
      (¬ theta_series_lie_algebra.shifted_set 𝔩 T ⊆ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) T → Module.finrank ℚ 𝔲 < theta_series_lie_algebra.product_height (pair_well_formed g 𝔲 ⊔ 𝔩) T) := by
  obtain ⟨a, n, d, -⟩ := ((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu
  have i := ((l.orbit_topology g r _ T h).2.2.2.1 _ (a.top_divides_y0 l)).1
  obtain ⟨n1, e1⟩ := ((l.orbit_topology g r _ T n).2.2.2.1 _ h).2.2.2.2 (predicate_implies_normalizer l 𝔲 h.2.1)
  obtain ⟨-, e2⟩ := ((l.orbit_topology g r _ T n).2.2.2.1 _ i).2.2.2.2 (predicate_implies_normalizer l 𝔲 i.2.1)
  have g_inverse_lipschitz := weight_meet_inequality l h (a.top_divides_y0 l) s
  have eventually_property_c_at_top := lie_ideal_monotone (show pair_well_formed g 𝔲 ⊔ 𝔩 ⊓ combined_lie_algebra 𝔲 T ≤ (pair_well_formed g 𝔲 ⊔ 𝔩) ⊓ combined_lie_algebra 𝔲 T from
    sup_le (le_inf le_sup_left le_sup_right) (inf_le_inf_right _ le_sup_right)) T
  have bounded_height_and_index_main_implication := lie_ideal_monotone (show pair_well_formed g 𝔲 ⊓ (𝔩 ⊓ combined_lie_algebra 𝔲 T) ≤ pair_well_formed g 𝔲 ⊓ 𝔩 from inf_le_inf_left _ inf_le_left) T
  refine ⟨n1, ((l.orbit_topology g r _ T n1).2.2.2.1 _ (a.top_divides_y0 l)).2.2.2.1.2 (by omega), fun c => ?_⟩
  have := ((l.orbit_topology g r _ T h).2.2.2.1 _ n).2.2.2.1.not.1 c
  rw [inf_comm] at this
  omega
lemma projection_complement_equality {𝔲 : Sub r} (hu : automorphic_data_structure_automorphic_equivariance_bounds 𝔲) {p T : triplet_structure (g + r)} (hp : p ∈ extended_siegel_domain g r) (h : T ∈ theta_series_lie_algebra.shifted_set (pair_well_formed g 𝔲) p) :
    theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 T) T = theta_series_lie_algebra.shifted_set (combined_lie_algebra 𝔲 p) p := by
  have a := (((l.orbit_stabilizer_axioms_2 g r).2.2 p hp).2.2.2.2.2 𝔲 hu).1
  have b := (((l.orbit_stabilizer_axioms_2 g r).2.2 T h.1).2.2.2.2.2 𝔲 hu).1
  have a' := a.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_right p h)
  have b' := b.kernel_membership_iff_stability.1 (lie_ideal_kernel_subset le_sup_right T ⟨hp, by simpa using neg_mem h.2⟩)
  have e : combined_lie_algebra 𝔲 T = combined_lie_algebra 𝔲 p := le_antisymm (sup_le (a'.point_stabilizer_le_submodule l) le_sup_right) (sup_le (b'.point_stabilizer_le_submodule l) le_sup_right)
  rw [e, a.equivalence_of_members a']
lemma exists_constant_step_bound (𝔲 : Sub r) : ∃ c : ℕ, ∀ (𝔩 : Lie (g + r)) N, (∀ A ∈ 𝔩, is_block_upper_triangular A) → spectral_gap_data 𝔩 N → spectral_gap_data (pair_well_formed g 𝔲 ⊔ 𝔩) (N + c) := by
  have fix : ∀ γ : multiplicative_submultiplicative (g + r), fixes_low_vectors γ → ∀ A ∈ pair_well_formed g 𝔲, omega_is_good γ.1 * A * omega_is_good γ⁻¹.1 = A := fun γ hγ A hA => by
    obtain ⟨S, -, rfl⟩ := ((l.seminorm_axioms_2 g r).2.2.1 𝔲 A).1 hA
    obtain ⟨a, ha, b, c, -, e⟩ := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).1 _).1 ((l.symplectic_embedding_axioms_2 g r).2.2.1 γ hγ).1
    have := (((l.symplectic_embedding_axioms_2 g r).1 ℚ).2.2 a ha b c).2.2 0 0 0 S (by simp [anti_commutes_with_J])
    rw [← e] at this
    rw [this, Matrix.mul_assoc, ← int_to_rat_mul, mul_inv_cancel, show omega_is_good (1 : multiplicative_submultiplicative (g + r)).1 = 1 from
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
    simp [make_tuple]
  obtain ⟨c, γ₀, h0, hc⟩ := (l.approx_eigen_valuation g r).1 (pair_well_formed g 𝔲)
  refine ⟨c, fun 𝔩 N hp ⟨γ, h1, hN⟩ => ⟨γ, h1, ?_⟩⟩
  have fiber_norm_scaling := predicate_implies_normalizer l 𝔲 hp
  let 𝔰 : Lie (g + r) :=
    { toSubmodule := (pair_well_formed g 𝔲).toSubmodule ⊔ 𝔩.toSubmodule
      lie_mem' := fun {x y} hx hy => by
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
        obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
        refine Submodule.mem_sup.2 ⟨⁅a, a'⁆ + ⁅a, b'⁆ + ⁅b, a'⁆, add_mem (add_mem ((pair_well_formed g 𝔲).lie_mem ha ha')
          ((LieSubalgebra.mem_normalizer_iff' _ _).1 (fiber_norm_scaling hb') a ha)) ((LieSubalgebra.mem_normalizer_iff _ _).1 (fiber_norm_scaling hb) a' ha'),
          ⁅b, b'⁆, 𝔩.lie_mem hb hb', ?_⟩
        rw [add_lie, lie_add, lie_add]; abel }
  have le : pair_well_formed g 𝔲 ⊔ 𝔩 ≤ 𝔰 := sup_le (fun _ x => Submodule.mem_sup_left x) fun _ x => Submodule.mem_sup_right x
  refine le_trans (b := 𝔰.toSubmodule) le (sup_le (hc.trans (Submodule.span_mono ?_)) (hN.trans (Submodule.span_mono ?_)))
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_left (b := 𝔩) a, B, fun i j => (b i j).trans (by push_cast; omega), by rw [e, fix _ h0 A a, fix _ h1 A a]⟩
  · rintro A ⟨a, B, b, e⟩
    exact ⟨le_sup_right (a := pair_well_formed g 𝔲) a, B, fun i j => (b i j).trans (by push_cast; omega), e⟩
end

lemma eight_times_le_E1 {c c' : ℝ} {τ : triplet_structure g} (h : hermite_reduction_conditions c τ) (hc : c' ≤ c) (c0 : 0 < c') : hermite_reduction_conditions c' τ :=
  ⟨h.1, fun i => hc.trans (h.2.1 i), fun i j => (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h.2.2.1 i j),
    fun m => (mul_le_mul_of_nonneg_right hc (Finset.sum_nonneg fun i _ =>
      mul_nonneg (c0.le.trans (hc.trans (h.2.1 i))) (sq_nonneg _))).trans (h.2.2.2.1 m), h.2.2.2.2⟩
theorem lw_from_8 (q : matrix_quadratic_form_bounds.number_theoretic_transfer.covering_set_existence_property) (go : base_data_existence_prop) (lc : bounded_degree_universal_property) : filtration_structure_module_map_teichmuller_2 := by
  have one : ∀ G, chain_threshold_structure fun M => ∃ c 𝒯, good_function_structure_probabilistic_independence_bounds G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ matrix_quadratic_form_bounds.number_theoretic_transfer.covering_set_property U := fun G =>
    chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (q G) (go G)) fun M _ ⟨⟨𝒯, lv, hq⟩, c₁, _, h⟩ => by
      obtain ⟨-, -, c, c', -, c0, le, -, red, -, b⟩ := id lv
      rcases le_total c' c₁ with e | e
      · obtain ⟨C, δ, d0, d⟩ := b.decay
        exact ⟨c₁, 𝒯, ⟨lv, h.red, { b with decay := ⟨C, δ, d0, fun τ x => d τ (eight_times_le_E1 x e c0)⟩ }, h.low, h.p_adic_main_theorem⟩, hq⟩
      · obtain ⟨C, C0, d⟩ := h.low
        exact ⟨c', 𝒯, ⟨lv, ⟨c0, fun τ x => (red τ x).imp fun _ y => eight_times_le_E1 y le c0⟩, b,
          ⟨C, C0, fun τ x => d τ (eight_times_le_E1 x e h.red.1)⟩, h.p_adic_main_theorem⟩, hq⟩
  intro g
  refine chain_threshold_structure.mono (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (chain_threshold_structure.tower_le_prod (one g) (one (g + g))) (lc (g + g)))
    (⟨64, by norm_num, fun _ _ h => h⟩ : chain_threshold_structure (64 ∣ ·))) fun M _ h => ⟨h.2, ?_, h.1.2⟩
  rintro G (rfl | rfl)
  exacts [h.1.1.1, h.1.1.2]
end theta_series_lie_algebra.height_bounds_and_theta_series_approximation
