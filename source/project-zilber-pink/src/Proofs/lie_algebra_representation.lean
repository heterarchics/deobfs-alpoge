import Proofs.anti_commutation_sigma_injectivity
import Proofs.block_diagonal_embedding

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top almost_complex_lattice_automorphic.Top.U
open scoped ComplexOrder
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Finset (Fin r → ℤ)} {ϖ : Fin r → ℤ}

theorem restrict_upper (d : A.det ≠ 0) (extract_witness_from_existential_bounded_field_degree_framework : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) : s.card ≤ 3 ^ r :=
  (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ => Finset.Icc (-1 : ℤ) 1) (fun m => ϖ - m ᵥ* A)
    (fun m a => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework m a i)))) fun a _ b _ e =>
      sub_eq_zero.1 (eq_zero_of_vecMul_eq_zero d (by rw [sub_vecMul, sub_right_injective e, sub_self]))).trans_eq (by simp)
theorem recursive_solution_characterization (a : ∀ m, m ∈ s ↔ weight_lattice_closure A ϖ m) (extract_witness_from_existential_bounded_field_degree_framework : ∀ m ∈ s, ∀ i, |(ϖ - m ᵥ* A) i| ≤ 1) (o : 0 ∈ s) {c : Fin r → ℂ} (c0 : ∀ i, c i ≠ 0)
    (y : s → ℂ) : (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * c i = y m) ↔
      y = fun m => ∏ i, (c i)⁻¹ ^ m.1 i := by
  have k : ∀ (m : Fin r → ℤ) j, (∏ i, (c i)⁻¹ ^ (m + Pi.single j 1 : Fin r → ℤ) i) * c j = ∏ i, (c i)⁻¹ ^ m i := fun m j => by
    simp only [Pi.add_apply, zpow_add₀ (inv_ne_zero (c0 _)), Finset.prod_mul_distrib]
    rw [Finset.prod_eq_single (f := fun i => (c i)⁻¹ ^ (Pi.single j 1 : Fin r → ℤ) i) j
      (fun i _ d => by rw [Pi.single_eq_of_ne d, zpow_zero]) (by simp), Pi.single_eq_same, zpow_one, inv_mul_cancel_right₀ (c0 j)]
  refine ⟨fun ⟨u, v⟩ => funext fun ⟨m, b⟩ => ?_, by rintro rfl; exact ⟨by simp, fun m m' i e => by simp only [e, k]⟩⟩
  have w := (a m).1 b
  induction w with
  | z => exact u.trans (by simp)
  | s m i w ih =>
    have q := (a m).2 w
    have t := abs_le.1 (extract_witness_from_existential_bounded_field_degree_framework m q i)
    generalize (ϖ - m ᵥ* A) i = x at b t
    obtain rfl | rfl | rfl : x = 1 ∨ x = 0 ∨ x = -1 := by omega
    · exact mul_right_cancel₀ (c0 i) ((v ⟨m, q⟩ ⟨_, b⟩ i rfl).trans ((ih q).trans (k m i).symm))
    · simpa only [Pi.single_zero, add_zero] using ih q
    · have e : m = m + Pi.single i (-1) + Pi.single i 1 := by rw [Pi.single_neg, neg_add_cancel_right]
      exact (v ⟨_, b⟩ ⟨m, q⟩ i e).symm.trans ((congrArg (· * c i) ((ih q).trans
        (congrArg (fun m : Fin r → ℤ => ∏ i, (c i)⁻¹ ^ m i) e))).trans (k _ i))
theorem existence_of_structured_representation (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (ad_orthogonality : Ab A (Set.range P.μ)) :
    ∃ (s : Finset (Fin r → ℤ)) (o : 0 ∈ s), s.card ≤ 3 ^ r ∧ ∃ Q : structure_lt_m L J E s,
      (∀ i, Q.ρ (P.e i) = intertwining_data_cone_pullback_descent s i ∧ Q.ρ (P.f i) = (intertwining_data_cone_pullback_descent s i)ᵀ) ∧
      (∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → Q.ρ x = 0) ∧ ∀ y : s → ℂ,
        (y ⟨0, o⟩ = 1 ∧ ∀ (m m' : s) i, m'.1 = m.1 + Pi.single i 1 → y m' * -P.c i = y m) ↔ y = Q.h := by
  have : LieAlgebra.IsKilling ℂ (G L) := membership_implies_lie_property L ℂ left_kernel_of_one_minus_eps
  obtain ⟨ϖ, ⟨w_is_grade_zero, w⟩, iterated_power_tower_bounded_height_finiteness⟩ := ad_orthogonality
  have d := nonsingular_implies_nonzero_det P.eval_shift_hom.1
  have t := P.eval_shift_hom.1.two
  obtain ⟨s, a, zeta_norm_bounds, extract_witness_from_existential_bounded_field_degree_framework⟩ := orbit_pair_finite d w
  have r' := shift_matrices_form_representation t P.eval_shift_hom.1.neg zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework
  have top := bounded_commuting_family.top P left_kernel_of_one_minus_eps cm
  obtain ⟨sf, nat_literal_bound⟩ : _ ∧ projection_pair_data (L := G L) A P.e P.f := bounded_commuting_family.nat_literal_bound P cm (RingEquiv.refl ℂ)
  have ne := fun i => (P.mem i).1
  obtain ⟨ρ, lie, val, z⟩ := nat_literal_bound.lie_rep_extension_with_vanishing d t ne r' shift_matrix_hermitian_eq_transpose top
  have o := (a 0).2 .z
  have ne' : ∀ i, intertwining_data_cone_pullback_descent s i ≠ 0 := fun i => (P.eval_shift_hom.1.con {i | intertwining_data_cone_pullback_descent s i ≠ 0} ((Function.ne_iff.1 w_is_grade_zero).imp fun i b q => b (by
      simpa [q] using (congrFun₂ (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework i) ⟨0, o⟩ ⟨0, o⟩).symm)) fun i b j c q => b (by
      have := r'.he i j
      rw [q, zero_lie, zero_lie, ← Int.cast_smul_eq_zsmul ℂ] at this
      exact (smul_eq_zero.1 this.symm).resolve_left (Int.cast_ne_zero.2 c))).ge trivial
  have E_in_algebra : ∀ i p q, intertwining_data_cone_pullback_descent s i p q ∈ E := fun i p q => by rw [intertwining_data_cone_pullback_descent, of_apply]; split_ifs; exacts [one_mem _, zero_mem _]
  refine ⟨s, o, restrict_upper d extract_witness_from_existential_bounded_field_degree_framework, ⟨ρ, _, lie, ad_trace_zero (L := G L) top lie val z, matrix_entry_in_integral_closure ρ lie (fun i => ⟨(P.mem i).2.1, fun p q =>
    Set.mem_of_eq_of_mem (congrFun₂ (val i).1 p q) (E_in_algebra i p q), fun p q => 
    Set.mem_of_eq_of_mem (congrFun₂ (val i).2 p q) (E_in_algebra i q p)⟩) z top, fun p => ⟨prod_mem fun i _ => zpow_mem
    (inv_mem (neg_mem (bounded_commuting_family.c_i_in_E P cm i))) _, ?_⟩, ad_L_anticommutes_with (star_linear_map L) star_preserves_lie_bracket star_involutive_2 (fun i => (P.mem i).2.2) top lie val z sf,
    fun x b => ad_trivial_kernel left_kernel_of_one_minus_eps (ext_of_mulVec_single fun l => (bounded_commuting_family.gen P (LinearMap.ker (ad L ℂ x).mulVecLin) (fun x u y v => ?_)
      (fun σ i => ?_) _).trans (zero_mulVec _).symm), fun σ => ?_⟩, val, z,
    recursive_solution_characterization a extract_witness_from_existential_bounded_field_degree_framework o fun i => neg_ne_zero.2 (sf i).1⟩
  · simp only [star_prod, star_zpow₀, star_inv₀, star_neg, show ∀ i, star (P.c i) = P.c i from fun i => (sf i).2.1]
  · rw [LinearMap.mem_ker, mulVecLin_apply] at u v ⊢
    rw [commutator_x, twisted_discriminant, u, v, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero, add_zero]
  · have : σ ∘ (ad L ℂ (σ.symm ∘ x) *ᵥ P.e i) = σ ∘ (0 : vec_2 n ℂ) := congrArg (fun w : vec_2 n ℂ => σ ∘ w)
      (equiv_extension_pointwise_iff (L := G L) top lie val nat_literal_bound r' d t ne ne' (b σ.symm) i).1
    rwa [star_commutes_with_ad_mul_vec, star_left_inverse, Q_times_opaque_zero_le_J] at this
  obtain ⟨q, hq⟩ := sup_of_scaled_elements (L := G L) (x := σ.symm ∘ unit_conjugate J) lie val z nat_literal_bound d (shift_matrix_commutator_diagonal t zeta_norm_bounds extract_witness_from_existential_bounded_field_degree_framework) (γ := σ.symm I) (μ := P.μ σ) fun i =>
    ⟨(eigenvector_transfer_under_star (P.eigenvalue_equation_for_P_e σ i)).trans (congrArg (· • P.e i) (by rw [map_mul, map_intCast])),
      (eigenvector_transfer_under_star (bounded_commuting_family.unit_factor_of_two P cm σ i)).trans (congrArg (· • P.f i) (by rw [map_neg, map_mul, map_intCast]))⟩
  obtain ⟨j, hj⟩ := integer_valued_function_range_two (ν := fun m : s => m.1 ⬝ᵥ P.μ σ) fun m m' =>
    (sub_dotProduct _ _ _).symm.trans_le (iterated_power_tower_bounded_height_finiteness _ ⟨σ, rfl⟩ _ _ ((a _).1 m.2) ((a _).1 m'.2))
  refine ⟨2 * q - 2 * j - 1, (-1) ^ j, fun m => 2 * j + 1 - 2 * (m.1 ⬝ᵥ P.μ σ : ℤ), zpow_ne_zero _ (by norm_num), fun m => ?_, ?_⟩
  · have u : 0 < ∏ i, ((-(σ (P.c i)).re)⁻¹ * (-1) ^ P.μ σ i) ^ m.1 i := Finset.prod_pos fun i _ => zpow_pos (bounded_commuting_family.reindexed_product_function P left_kernel_of_one_minus_eps cm σ i) _
    have v : σ (∏ i, (-P.c i)⁻¹ ^ m.1 i) = (∏ i, (-(σ (P.c i)).re)⁻¹ ^ m.1 i : ℝ) := by
      push_cast
      simp only [map_prod, map_zpow₀, map_inv₀, map_neg, conj_eq_iff_re.1 ((bounded_commuting_family.nat_literal_bound P cm σ).1 _).2.1]
    simp only [mul_zpow, Finset.prod_mul_distrib, ← _root_.zpow_mul, prod_neg_one_pow, mul_comm (P.μ σ _)] at u
    rw [v, ofReal_re]
    rcases hj m with g | g <;> rw [show ∑ i, _ = _ from g] at u <;> simp only [g]
    · exact ⟨.inl (by ring), u.trans_eq (by ring)⟩
    · exact ⟨.inr (by push_cast; ring), u.trans_eq (by rw [zpow_add_one₀ (by norm_num)]; push_cast; ring)⟩
  · refine (congrArg (fun M : Matrix s s ℂ => (2 : ℂ) • M.map σ) hq).trans ?_
    refine (congrArg _ (diagonal_map (map_zero σ))).trans ((diagonal_smul _ _).symm.trans (congrArg diagonal (funext fun m => ?_)))
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_sub, map_ratCast, map_intCast, RingEquiv.apply_symm_apply]
    push_cast; ring
theorem reduce_mod_n_eq_map (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) {ρ ρ' : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ}
    (l : ∀ x y, ρ (ad L ℂ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x) (l' : ∀ x y, ρ' (ad L ℂ x *ᵥ y) = ρ' x * ρ' y - ρ' y * ρ' x)
    (v : ∀ i, ρ (P.e i) = ρ' (P.e i) ∧ ρ (P.f i) = ρ' (P.f i))
    (z : ∀ x, (∀ i, ad L ℂ x *ᵥ P.e i = 0 ∧ ad L ℂ x *ᵥ P.f i = 0) → ρ x = ρ' x) (x) : ρ x = ρ' x :=
  have k : ∀ y x, ρ y = ρ' y → ρ x = ρ' x → ρ (ad L ℂ y *ᵥ x) = ρ' (ad L ℂ y *ᵥ x) := fun y x a b => by rw [l, l', a, b]
  all (L := G L) (bounded_commuting_family.top P left_kernel_of_one_minus_eps cm) (LinearMap.eqLocus ρ ρ') z v (fun i x a => ⟨k _ x (v i).1 a, k _ x (v i).2 a⟩) x
theorem structure_lt_m.representation_index_reindexing (R : structure_lt_m L J E ι) {κ τ : Type} [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] [Nonempty κ]
    (o : τ ≃ ι × κ) : ∃ Q : structure_lt_m L J E τ, (Q.h = fun j => R.h (o j).1) ∧
      ∀ x, Q.ρ x = (blockDiagonal fun _ => R.ρ x).submatrix o o := by
  obtain ⟨Φ, u, a, b, c⟩ := block_diagonal_algebra_embedding (E := E) o
  refine ⟨⟨Φ.toLinearMap ∘ₗ R.ρ, fun j => R.h (o j).1, fun x y => (congrArg Φ (R.lie x y)).trans (by
    rw [map_sub, map_mul, map_mul]; rfl), fun x => (c _).1 (R.tr x), fun k => (c _).2.2.2 (R.matrix_eq_entrywise k), fun p => R.hm _, fun x => ?_,
    fun x z => R.inj x fun σ => a _ (z σ), fun σ => ?_⟩, rfl, fun x => u _⟩
  · have := congrArg Φ (R.ad_L_anticommutes_with x)
    rwa [map_add, map_mul, map_mul, map_zero, b, (c _).2.1] at this
  · obtain ⟨a, η, ε, u, v, w⟩ := R.eigenvalue_equation_for_P_e σ
    have := congrArg Φ w
    rw [map_smul, b, (c _).2.2.1] at this
    exact ⟨a, η, fun j => ε (o j).1, u, fun j => v _, this⟩
theorem lie_algebra_realization {V : Type} [AddCommGroup V] [Module ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] V) (a : ∀ x y, B x y = -B y x)
    (j : ∀ x y z, B x (B y z) - B y (B x z) = B (B x y) z) (b₀ : Module.Basis (Fin n) ℚ V) {d : ℚ} (d0 : d ≠ 0)
    (c : Fin n × Fin n × Fin n → ℤ) (hc : ∀ p, (c p : ℚ) = d * b₀.repr (B (b₀ p.1) (b₀ p.2.2)) p.2.1) :
    ∃ (L : structure_alt_jac n) (e : V ≃ₗ[ℚ] vec_2 n ℚ), (∀ x y, e (B x y) = ad L ℚ (e x) *ᵥ e y) ∧ (∀ i k j, L.c i k j = c (i, k, j)) ∧
      ∀ k, e.symm (Pi.single k 1) = d • b₀ k := by
  let b := b₀.isUnitSMul fun _ => d0.isUnit
  have hb : ∀ i, b i = (d : ℚ) • b₀ i := fun i => b₀.isUnitSMul_apply _ i
  let Φ : V →ₗ[ℚ] sq_matrix n ℚ := (LinearMap.toMatrix b b).toLinearMap ∘ₗ B
  have boolean_component_weight : ∀ x y, Φ x *ᵥ b.equivFun y = b.equivFun (B x y) := fun x y => LinearMap.toMatrix_mulVec_repr b b (B x) y
  have e : ∀ i j, B (b i) (b j) = ∑ k, (c (i, k, j) : ℚ) • b k := fun i j => by
    have : ∀ k, (c (i, k, j) : ℚ) = d * b₀.repr (B (b₀ i) (b₀ j)) k := fun k => hc (i, k, j)
    simp only [hb, this, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← b₀.sum_repr (B (b₀ i) (b₀ j))]
    simp only [Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by congr 1; ring
  have r : ∀ i j k, (c (i, k, j) : ℚ) = b.repr (B (b i) (b j)) k := fun i j k => by rw [e, b.repr_sum_self]
  have p : ∀ i, (of fun k j => c (i, k, j)).map (Int.cast : ℤ → ℚ) = Φ (b i) := fun i => Matrix.ext fun k j =>
    (r i j k).trans (LinearMap.toMatrix_apply b b (B (b i)) k j).symm
  refine ⟨⟨fun i => of fun k j => c (i, k, j), fun i j k => Int.cast_injective (α := ℚ) ?_, fun i i' => ?_⟩, b.equivFun,
    fun x y => ?_, fun _ _ _ => rfl, fun k => by rw [← hb]; simp [Pi.single_apply]⟩
  · simp only [of_apply, Int.cast_neg, r]
    rw [a]; simp
  · refine Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective ?_
    let F := (Int.castRingHom ℚ).mapMatrix (m := Fin n)
    have p' : ∀ i, F (of fun k j => c (i, k, j)) = Φ (b i) := p
    change F _ = F _
    simp only [map_sub, map_mul, map_sum, map_zsmul, p', of_apply, ← Int.cast_smul_eq_zsmul ℚ]
    simp only [← map_smul]
    rw [← map_sum, ← e]
    refine ext_of_mulVec_single fun l => ?_
    obtain ⟨z, hz⟩ := b.equivFun.surjective (Pi.single l 1)
    rw [← hz, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, boolean_component_weight, boolean_component_weight, boolean_component_weight, boolean_component_weight, boolean_component_weight, ← map_sub, j]
  · rw [← boolean_component_weight, ad]
    simp only [p, ← map_smul]
    rw [← map_sum, b.sum_equivFun]
open almost_complex_lattice_automorphic.LT.M.structure_lt_m
theorem structure_lt_m.extension_of_representation {D : data_bundle_almost_complex_lattice_automorphic} (R : structure_lt_m D.L D.y₀ E (Fin (r + 1))) (cm : matrix_entrywise_bounded_analytic E) (height_zero_real : 0 < r) (z : D.y₀ ≠ 0) (e : M.trace_zero_sl2_subalgebra E R.h ≃ₗ[ℚ] vec_2 n ℚ)
    (he : ∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) : ∃ (α : Matrix (Fin n) (Fin D.n) ℚ) (pt : map_to_real_x α *ᵥ D.y₀ ∈ special_mu_set L),
      morphism_data_spectral_diophantine_framework D ⟨n, L, _, pt⟩ α 0 ∧ ∃ P : root_data_structure L (map_to_real_x α *ᵥ D.y₀) E (CartanMatrix.A r) ⊤, (P.normalization_structure ∧ ∃ σ, P.μ σ ≠ 0) ∧
        ∃ R' : structure_lt_m L (map_to_real_x α *ᵥ D.y₀) E (Fin (r + 1)), R'.h = R.h ∧ R'.ρ = norm_at_infty e ∧ (∀ x, R'.ρ (map_int_poly_to_rat ℂ α *ᵥ x) = R.ρ x) ∧
          ∀ i, R'.ρ (P.e i) = single i.castSucc i.succ 1 ∧ P.e i ∈ R'.is_pull_family := by
  have := cm.1
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure E
  have v1 : ∀ {n} (k : Fin n), p_adic_val ℂ (Pi.single k 1) = Pi.single k 1 := fun k => funext fun j => by
    simp [p_adic_val, Pi.single_apply, apply_ite]
  let g : vec_2 D.n ℚ →ₗ[ℚ] M.trace_zero_sl2_subalgebra E R.h := (R.ρ.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft _).codRestrict
    (M.trace_zero_sl2_subalgebra E R.h).toSubmodule fun x => show R.ρ (p_adic_val ℂ x) ∈ M.trace_zero_sl2_subalgebra E R.h from ⟨fun p q => by
      rw [rho_linear_decomposition, Matrix.sum_apply]; exact sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (R.matrix_eq_entrywise k p q), R.tr _,
      (congrArg (fun w => _ + _ * R.ρ w) (funext fun k => (star_ratCast (x k)).symm)).trans (R.ad_L_anticommutes_with (p_adic_val ℂ x))⟩
  have g1 : ∀ x, (g x).1 = R.ρ (p_adic_val ℂ x) := fun _ => rfl
  obtain ⟨α, a⟩ : ∃ α : Matrix (Fin n) (Fin D.n) ℚ, ∀ x, α *ᵥ x = e (g x) :=
    ⟨LinearMap.toMatrix' (e.toLinearMap ∘ₗ g), LinearMap.toMatrix'_mulVec _⟩
  have log_house : intertwines_ad D.L L α := fun x => ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, a, a, a, ← he]
    refine congrArg e (Subtype.ext ?_)
    rw [LieSubalgebra.coe_bracket, g1, g1, g1, ← matrix_rat_cast_vec_mul, ← ad_commutes_with_cast, R.lie, Ring.lie_def]
  have k : ∀ x, norm_at_infty e (map_int_poly_to_rat ℂ α *ᵥ x) = R.ρ x := fun x => by
    rw [rho_linear_decomposition R.ρ]
    refine (rho_linear_decomposition (norm_at_infty e ∘ₗ (map_int_poly_to_rat ℂ α).mulVecLin) x).trans (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
    rw [← v1, LinearMap.comp_apply, mulVecLin_apply, matrix_rat_cast_vec_mul, a]
    exact (cast_rational_vector_eq_symm_fst e _).trans (congrArg _ (e.symm_apply_apply _))
  have j : unit_conjugate (map_to_real_x α *ᵥ D.y₀) = map_int_poly_to_rat ℂ α *ᵥ unit_conjugate D.y₀ := (mat_vec_mul_commutes_real_embedding _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => ofReal_ratCast _))
  let R' : structure_lt_m L (map_to_real_x α *ᵥ D.y₀) E (Fin (r + 1)) := ⟨norm_at_infty e, R.h, ad_commutator_expansion _ fun i j => by
      have := cast_rational_vector_eq_symm_fst e (e ⁅e.symm (Pi.single i 1), e.symm (Pi.single j 1)⁆)
      rw [e.symm_apply_apply, he, e.apply_symm_apply, e.apply_symm_apply] at this
      exact this.symm.trans ((Fintype.linearCombination_apply _ _ _).trans (Finset.sum_congr rfl fun k _ => by
        rw [Function.comp, ad_single_entry_computation, Rat.cast_intCast])),
    fun x => (trace_zero_and_conjugate_diagonal_identity e x).1, fun l p q => by
      rw [norm_at_infty, Fintype.linearCombination_apply_single, one_smul]; exact (e.symm _).2.1 p q, R.hm, fun x => (trace_zero_and_conjugate_diagonal_identity e x).2,
    vanishing_under_all_ring_autos_implies_zero e K, fun σ => by rw [j, reindexed_product_function, k]; exact R.eigenvalue_equation_for_P_e σ⟩
  have s := fun M => existence_of_galois_equivariant_matrix e K cm.2.1 (fun a m => (cm.2.2 starRingAut a m).1) R.hm R.h_nonzero (M := M)
  have surjectivity_alpha : ∀ p q, p ≠ q → ∃ x : vec_2 n ℂ, (∀ k, x k ∈ E) ∧ R'.ρ x = single p q 1 ∧ x ∈ R'.is_pull_family := fun p q d =>
    (s _ (fun a b => by rw [single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) (trace_single_eq_of_ne _ _ _ d)).imp
      fun x h => ⟨h.1, h.2.1, h.2.2.1⟩
  have pt := R'.scaled_y0 cm fun x u => funext fun l => ofReal_eq_zero.1 (congrFun (R'.inj (unit_conjugate x) fun σ => eval2_U_j_scaling (R'.tr _) fun p q d => by
    obtain ⟨w, -, b, -⟩ := surjectivity_alpha p q d
    rw [← b, ← R'.lie, ← star_left_inverse σ w, ← star_commutes_with_ad_mul_vec, ad_complex_lifts_real, u, Matrix.map_zero _ ofReal_zero, zero_mulVec, Q_times_opaque_zero_le_J, map_zero]) l)
  obtain ⟨P, hP⟩ := R'.linear_form_in_ideal cm height_zero_real surjectivity_alpha fun W w x => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun l _ => W.smul_mem _ ((W.smul_mem_iff (two_ne_zero' ℂ)).1 ?_)
    obtain ⟨y, -, -, b, c⟩ := s _ (e.symm (Pi.single l 1)).2.1 (e.symm (Pi.single l 1)).2.2.1
    have := c (e.symm _).2
    rw [Subtype.coe_eta, e.apply_symm_apply] at this
    exact (congrArg (· ∈ W) (this.trans (congrArg _ (v1 l)))).mp (sum_mem fun t _ => w _ _ b)
  have i : Function.Injective α.mulVec := (injective_iff_map_eq_zero α.mulVecLin).2 fun x u =>
    R.rho_injective_on_rationals ((g1 x).symm.trans (congrArg _ (e.map_eq_zero_iff.1 ((a x).symm.trans u))))
  refine ⟨α, pt, intertwiner_trivial_at_zero lie_algebra_property_instance log_house i (mem_connectedComponentIn D.mem) pt (mem_connectedComponentIn pt), P,
    ⟨hP.1, nonzero_mu_component P pt fun u => z (funext fun l => ofReal_eq_zero.1 (congrFun (R.inj (unit_conjugate D.y₀) fun σ => ?_) l))⟩, R', rfl, rfl, k, hP.2⟩
  rw [← k, ← reindexed_product_function, ← j, u, show unit_conjugate (0 : vec_2 n ℝ) = 0 from funext fun _ => ofReal_zero, Q_times_opaque_zero_le_J, map_zero]

end almost_complex_lattice_automorphic.LT.M
