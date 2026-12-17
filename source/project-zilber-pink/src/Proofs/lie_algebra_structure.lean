import Proofs.lie_algebra_star_map
import Proofs.lie_intertwining_algebra
import Proofs.cartan_root_vectors
import Proofs.complex_automorphism_extension
import Proofs.tau_matrix_decomposition

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.M
open Matrix Complex almost_complex_lattice_automorphic.Lie almost_complex_lattice_automorphic.L almost_complex_lattice_automorphic.Top almost_complex_lattice_automorphic.Top.U
variable {n r : ℕ} {L : structure_alt_jac n} {J : vec_2 n ℝ} {E : filtration_structure_filtration_weight_decomposition} {A : Matrix (Fin r) (Fin r) ℤ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem nonempty_finite_dim_rational_structure (F : filtration_structure_filtration_weight_decomposition) [FiniteDimensional ℚ F] : Nonempty (normal_basis_data F) := normal_basis_exists fun φ =>
  (matrix_quadratic_form_bounds.F.countable_subfield_automorphism_extension_main F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ.toRingHom
omit [Fintype ι] [DecidableEq ι] in
theorem rho_linear_decomposition (ρ : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (x : vec_2 n ℂ) : ρ x = ∑ k, x k • ρ (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp only [map_sum, map_smul]
omit [Fintype ι] [DecidableEq ι] in
theorem coefficient_map_commutes (ρ : vec_2 n ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : ℂ ≃+* ℂ) (x : vec_2 n ℂ) :
    (ρ x).map σ = ∑ k, σ (x k) • (ρ (Pi.single k 1)).map σ := by
  rw [rho_linear_decomposition ρ x]; ext; simp [Matrix.sum_apply]
theorem ad_single_entry_computation {R : Type} [CommRing R] (i j k : Fin n) : (ad L R (Pi.single i 1) *ᵥ Pi.single j 1) k = L.c i k j := by
  simp [ad, Pi.single_apply, Matrix.sum_apply]
theorem structure_lt_m.rho_injective_on_rationals (R : structure_lt_m L J E ι) {c : vec_2 n ℚ} (z : R.ρ (p_adic_val ℂ c) = 0) : c = 0 := funext fun k =>
  Rat.cast_eq_zero.1 (congrFun (R.inj _ fun σ => (congrArg R.ρ (funext fun _ => map_ratCast σ _)).trans z) k)
theorem structure_lt_m.diophantine_union (R : structure_lt_m L J E ι) (cm : matrix_entrywise_bounded_analytic E) : ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure L J g m) := by
  have := cm.1
  obtain ⟨F, _, hF⟩ := exists_real_form E
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure F
  obtain ⟨g, ρ, z, t, a, b, c, d, e⟩ := M.diophantine_union K hF cm.2.2 (B := fun k => R.ρ (Pi.single k 1)) (y := J) cm.2.1 R.matrix_eq_entrywise
    (fun p => (hF _).2 (R.hm p)) (fun k => by simpa only [Pi.star_single, star_one] using R.ad_L_anticommutes_with (Pi.single k 1)) fun σ => by
      simpa only [coefficient_map_commutes R.ρ σ (_ ∘ _), Function.comp_apply, RingEquiv.apply_symm_apply, unit_conjugate] using R.eigenvalue_equation_for_P_e σ
  obtain ⟨τ, p, q⟩ := implies_delta_to_real_matrix_properties (e _ rfl).1 (e _ rfl).2
  exact ⟨g, _, ⟨⟨ρ, z, t, τ, Fintype.linearIndependent_iff.2 fun c u => congrFun (R.rho_injective_on_rationals ((rho_linear_decomposition _ _).trans ((a c).1 u))),
    fun i j => (a _).2 i j (by rw [← R.lie, rho_linear_decomposition]; simp only [ad_single_entry_computation, Rat.cast_intCast]), b, c, d, p, q⟩⟩⟩
theorem exists_structure_for_zero_in (h : 0 ∈ special_mu_set L) : ∃ g m, Nonempty (automorphic_forms_lie_algebra.group_action_separation_structure L 0 g m) := by
  obtain ⟨z, T, a, b, c, d⟩ := posdef_rational_matrix_decomposition (Q := -transpose_relation L ℚ) (by
    have := h.2
    rw [ad_zero_simultaneous_diagonalization_lie, zero_pow two_ne_zero, smul_zero, add_zero, mul_one] at this
    convert this using 1
    ext; simp [transpose_relation])
  have s : ∀ x : vec_2 n ℚ, ad L ℚ x = ∑ k, x k • ad L ℚ (Pi.single k 1) := fun x => by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp only [ad_finset_sum, ad_smul_linear_bilinear_symplectic_bounds]
  refine ⟨n, 1, ⟨⟨fun i => fromBlocks (ad L ℚ (Pi.single i 1)) 0 0 (-(ad L ℚ (Pi.single i 1))ᵀ), fun _ => z, fun _ => 1, T,
    Fintype.linearIndependent_iff.2 fun c u => congrFun (ad_trivial_kernel h ((s c).trans (Matrix.ext fun p q => ?_))),
    fun i j => commutator_preserved_under_block_embedding (by rw [← ad_antisymmetry_lie_algebra_adjoint_properties, s]; simp only [ad_single_entry_computation]), fun i => fromBlocks_anti_commutator_with_J _, fun _ => a, fun _ => ⟨fun i => b _ (by
      rw [mul_neg, neg_mul, ← neg_add, ad_antisymmetry_simultaneous_diagonalization_lie, neg_zero]), fun _ => rfl⟩, c, by simpa [matrix_quadratic_form_bounds.is_eigenvalue_condition] using d⟩⟩⟩
  simpa [Matrix.sum_apply] using congrFun₂ u (.inl p) (.inl q)

theorem transpose_weight_condition (h : finite_type_cartan_matrix A) {l μ : Fin r → ℤ} (z : μ ≠ 0) (a : paired_relation_structure A l μ) : dominant_weight_condition Aᵀ l := by
  have k := h.con {i | ∃ μ, paired_relation_structure A l μ ∧ μ i ≠ 0} ((Function.ne_iff.1 z).imp fun i b => ⟨μ, a, b⟩) fun i ⟨μ, a, b⟩ j c => by
    refine (_root_.em (μ j = 0)).elim (fun y => ⟨μ - Pi.single i (μ i) ᵥ* Aᵀ, fun m m' o o' => ?_, ?_⟩) fun y => ⟨μ, a, y⟩
    · rw [reduce_dot_product]
      convert a _ _ (o.s m i) (o'.s m' i) using 2
      rw [mulVec_transpose, sub_vecMul]
      simp only [Pi.sub_apply, Pi.single_sub]; abel
    · obtain ⟨d, d1, d2⟩ := h.pos
      have := congrFun₂ d2.1 i j
      rw [conjTranspose_apply, star_trivial, mul_diagonal, mul_diagonal] at this
      simpa [y, b] using left_ne_zero_of_mul (this ▸ mul_ne_zero c (d1 j).ne')
  have q : ∀ j m', weight_lattice_closure Aᵀ (Aᵀ j) m' → ∀ m, weight_lattice_closure A l m → |(Pi.single j 1 - m') ⬝ᵥ (l - m ᵥ* A)| ≤ 1 := fun j m' o => by
    induction o with
    | z =>
      intro m o
      obtain ⟨μ, a, b⟩ := k.ge (Set.mem_univ j)
      have u := a _ _ o (o.s m j)
      have v := a _ _ (o.s m j) o
      rw [sub_add_cancel_left, neg_dotProduct, single_dotProduct] at u
      rw [add_sub_cancel_left, single_dotProduct] at v
      rw [sub_zero, single_dotProduct, one_mul]
      exact (le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs b)).trans ((abs_mul _ _).ge.trans (abs_le'.2 ⟨v, u⟩))
    | s m' i _ ih =>
      intro m o
      have := ih _ (o.s m i)
      rw [add_vecMul, ← sub_sub, reduce_dot_product, sub_sub, mulVec_sub, mulVec_single_one, ← vecMul_transpose] at this
      exact this
  rintro _ ⟨j, m, o, rfl⟩
  simpa only [zero_vecMul, sub_zero] using q j m o 0 .z

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem trivial_kernel_implies_ordering (P : root_data_structure L J E A ⊤) (left_kernel_of_one_minus_eps : J ∈ special_mu_set L) (cm : matrix_entrywise_bounded_analytic E) (z : J ≠ 0) {g m} (C : automorphic_forms_lie_algebra.group_action_separation_structure L J g m) :
    Ab A (Set.range P.μ) := by
  let φ : matrix_quadratic_form_bounds.matrix_over g ℚ →+* matrix_quadratic_form_bounds.matrix_over g ℂ := (Rat.castHom ℂ).mapMatrix
  obtain ⟨ρ, hρ⟩ : ∃ ρ : vec_2 n ℂ →ₗ[ℂ] matrix_quadratic_form_bounds.matrix_over g ℂ, ∀ x, ρ x = ∑ k, x k • φ (C.ρ k) :=
    ⟨Fintype.linearCombination ℂ fun k => φ (C.ρ k), fun _ => rfl⟩
  have lie : ∀ x y, ⁅ρ x, ρ y⁆ = ρ (ad L ℂ x *ᵥ y) := fun x y => by
    rw [hρ, hρ, hρ]
    refine (ad_commutator_expansion _ (fun i j => ?_) x y).symm
    rw [← map_mul, ← map_mul, ← map_sub, C.lie]
    ext; simp [φ, Matrix.sum_apply]
  have := cm.1
  obtain ⟨K⟩ := nonempty_finite_dim_rational_structure E
  have inj : ∀ x, ρ x = 0 → x = 0 := fun x q => K.inj (B := fun k (p : _ × _) => (C.ρ k p.1 p.2 : ℂ))
    (fun _ _ => SubfieldClass.ratCast_mem E _) (fun c u => funext (Fintype.linearIndependent_iff.1 C.ind c
      (Matrix.ext fun a b => by rw [Matrix.sum_apply]; exact_mod_cast u (a, b)))) fun t p => by
    simpa [hρ, φ, Matrix.sum_apply] using congrFun₂ q p.1 p.2
  have nat_literal_bound : ∀ σ : ℂ ≃+* ℂ, projection_pair_data A (fun i => ρ (σ ∘ P.e i)) fun i => ρ (σ ∘ P.f i) := fun σ =>
    have r := (bounded_commuting_family.nat_literal_bound P cm σ).2
    ⟨fun i j => by rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.he i j), fun i j => by
      rw [lie, lie, ← map_zsmul]; exact congrArg ρ (r.hf i j), fun i j d => by
      rw [lie, ← ρ.map_zero]; exact congrArg ρ (r.eval_shifted i j d)⟩
  have ne := fun σ i q => U.bounded_commuting_family.spectrum_ncard P σ i (inj _ q)
  obtain ⟨l, p_adic_prime_nonzero, v, v0, q⟩ := (nat_literal_bound (RingEquiv.refl ℂ)).wt (V := Fin g ⊕ Fin g → ℂ) P.eval_shift_hom.1.two (ne _) ⟨0, P.eval_shift_hom.2⟩ fun q =>
    ne _ _ (ext_of_mulVec_single fun i => (LinearMap.congr_fun q _).trans (zero_mulVec _).symm)
  obtain ⟨x, sq, cast_to_complex⟩ : ∃ x : matrix_quadratic_form_bounds.matrix_over g ℂ, x * x = -1 ∧ x = (2 : ℂ) • ρ (unit_conjugate J) + ∑ k, (C.t k : ℂ) • φ (C.z k) := by
    obtain ⟨a, -, -, -, b⟩ := (matrix_quadratic_form_bounds.period_domain_axiom_holds_matrix_quadratic_form_bounds g).1 _ C.mem
    refine ⟨ofRealHom.mapMatrix (matrix_quadratic_form_bounds.cast_to_complex C.τ₀), by rw [← map_mul, a, map_neg, map_one], ?_⟩
    rw [← (b _).1 C.cast_to_complex]
    ext; simp [hρ, φ, unit_conjugate, Matrix.sum_apply]
  have embed_single_coord : ∀ (y : vec_2 n ℂ) (c : ℂ), ad L ℂ (unit_conjugate J) *ᵥ y = c • y → ⁅x, ρ y⁆ = (2 * c) • ρ y := fun y c u => by
    rw [cast_to_complex, add_lie, smul_lie, lie, u, map_smul, smul_smul, hρ y]
    simp only [sum_lie, lie_sum, smul_lie, lie_smul, Ring.lie_def (φ _), ← map_mul, (C.exists_commute _).1, sub_self, smul_zero,
      Finset.sum_const_zero, add_zero]
  have iterated_power_tower_bounded_height_finiteness : ∀ σ, paired_relation_structure A l (P.μ σ) := fun σ => by
    have a := fun i => And.intro ((embed_single_coord _ _ (P.eigenvalue_equation_for_P_e σ i)).trans (congrArg (· • _) (by ring : _ = P.μ σ i * (2 * I))))
      ((embed_single_coord _ _ (bounded_commuting_family.unit_factor_of_two P cm σ i)).trans (congrArg (· • _) (by ring : _ = -(P.μ σ i * (2 * I)))))
    obtain ⟨c, w⟩ := weight_vector_with_integer_data.z (A := A) (l := l) (v := σ ∘ v) a (fun u => v0 (funext fun i => σ.map_eq_zero_iff.1 (congrFun u i)))
      fun j => by
        have u := q j
        rw [lie] at u ⊢
        rw [← star_commutes_with_ad_mul_vec]
        refine funext fun i => show (_ *ᵥ _) i = _ from ?_
        have := congrArg σ (congrFun (show ρ (ad L ℂ (P.e j) *ᵥ P.f j) *ᵥ v = _ from u) i)
        generalize ad L ℂ (P.e j) *ᵥ P.f j = y at this ⊢
        simpa [hρ, φ, mulVec, dotProduct, Matrix.sum_apply] using this
    have k : ∀ m, weight_lattice_closure A l m → weight_vector_with_integer_data (Fin g ⊕ Fin g → ℂ) x c A _ _ (P.μ σ) l m := fun m o => by
      induction o with
      | z => exact w
      | s m i _ ih => exact ih.s (nat_literal_bound σ) P.eval_shift_hom.1.two (ne σ) a i
    exact fun m m' o o' => (k m o).iterate_R_ge_two (fun w => (mulVec_mulVec _ _ _).trans (by rw [sq, neg_mulVec, one_mulVec])) (k m' o')
  obtain ⟨σ, u⟩ := nonzero_mu_component P left_kernel_of_one_minus_eps z
  exact ⟨l, ⟨p_adic_prime_nonzero, transpose_weight_condition P.eval_shift_hom.1 u (iterated_power_tower_bounded_height_finiteness σ)⟩, Set.forall_mem_range.2 iterated_power_tower_bounded_height_finiteness⟩

theorem bounded_solution_existence_instance : function_growth_property := fun _ _ _ left_kernel_of_one_minus_eps _ _ _ P cm => ⟨fun h => h.elim (fun e => by subst e; exact exists_structure_for_zero_in left_kernel_of_one_minus_eps) fun a =>
  let ⟨_, _, ⟨R⟩⟩ := rep P left_kernel_of_one_minus_eps cm a; R.diophantine_union cm, fun ⟨_, _, ⟨C⟩⟩ => or_iff_not_imp_left.2 fun z => trivial_kernel_implies_ordering P left_kernel_of_one_minus_eps cm z C⟩
end almost_complex_lattice_automorphic.LT.M
