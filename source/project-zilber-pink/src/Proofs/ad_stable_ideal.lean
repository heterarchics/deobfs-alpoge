import Proofs.eigenvalue_cyclic_vector

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.LT.A.K
open Matrix almost_complex_lattice_automorphic.L Module Polynomial
open almost_complex_lattice_automorphic.lie_adjugation_intertwining (is_symplectic_form wt of_lb_and top_divides_y0 is_ad_invariant is_rat_of reduction_data_lie_adjugation_intertwining reduction_existence_statement charpoly_conjugacy_statement)
open Algebra (adjoin)
variable {n : ℕ} {L : structure_alt_jac n} {K : Type} [Field K] [CharZero K] {A M N : sq_matrix n K} {V W I w_exists : is_symplectic_form n K} {a b c s h u v w x y z : vec_2 n K}
  {J : vec_2 n ℝ} (left_kernel_of_one_minus_eps : J ∈ special_mu_set L)
variable (L I) in
def structure_idempotent_commutation : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem mem_ad_stabilizer_iff : x ∈ top_divides_y0 L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [top_divides_y0, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, ad_antisymmetric_simultaneous_diagonalization_lie x, neg_mem_iff]
omit [CharZero K] in
theorem ad_stabilizer_top_iff_stable : top_divides_y0 L I = ⊤ ↔ structure_idempotent_commutation L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => mem_ad_stabilizer_iff)
omit [CharZero K] in
theorem structure_idempotent_commutation.r (i : structure_idempotent_commutation L I) (m : x ∈ I) (y : vec_2 n K) : ad L K x *ᵥ y ∈ I := by rw [ad_antisymmetric_simultaneous_diagonalization_lie]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem c_vertex_element (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, kappa_abs_sum L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, kappa_abs_sum L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, double_submodule_via_product⟩ := orthogonal_complement_projection V nd z
  refine ⟨u, u1, fun w d => ⟨double_submodule_via_product w d, nd _ (by rw [ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [ad_antisymmetric_simultaneous_diagonalization_lie, map_neg, LinearMap.neg_apply, adjugate_relation_inverse, neg_neg]
  exact double_submodule_via_product _ (s w d x f)
variable (L I a) in
def tau_condition : is_symplectic_form n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (ad_linear_map_simultaneous_diagonalization_lie L K)
include left_kernel_of_one_minus_eps
theorem derivation_is_inner_adjoint (d : cyclic_vector_property_cartan_subalgebra_spectral A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  derivation_is_inner_simultaneous_diagonalization_lie left_kernel_of_one_minus_eps (d (LinearMap.eqLocus (ad_linear_map_simultaneous_diagonalization_lie L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K s)) (f : K →+ K) : ∃ t, local_chart_independence_structure (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := normalizer_element_has_weight (ad L K s) f
  obtain ⟨t, rfl⟩ := derivation_is_inner_adjoint left_kernel_of_one_minus_eps d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [twisted_discriminant, g, g', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem rational_scaling_surjective_adjoin (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : vec_2 n K), k ≠ 0 ∧ of_lb_and L t = ⊤ ∧ local_chart_independence_structure (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, kappa_injective⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep left_kernel_of_one_minus_eps d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero kappa_injective, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact gv_minus_v_in_submodule.2 (eigenvector_in_weight_space (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem ad_action_injective_on_basis {m : ℕ} (e : Basis (Fin m) K (vec_2 n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  ad_L_injective_char_zero left_kernel_of_one_minus_eps (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := matrix_block_diagonal_support L x) (f₂ := matrix_block_diagonal_support L y) k)))
theorem orthogonal_to_adjoin_implies_zero (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → kappa_abs_sum L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.ext_galois_basis
  refine ad_action_injective_on_basis left_kernel_of_one_minus_eps e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, ad_zero_simultaneous_diagonalization_lie, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep left_kernel_of_one_minus_eps d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((trace_equals_sum_of_eigenvalues e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((ad_trace_bilinear_form s u).symm.trans (k u (d.lift_zero_mem g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem adjoin_full_rank_in_ideal (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → of_lb_and L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.ext_galois_basis
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (matrix_block_diagonal_support L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((span_rational_characterization
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, p_adic_prime_nonzero, g, g'⟩ := rational_scaling_surjective_adjoin left_kernel_of_one_minus_eps d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.lift_zero_mem g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 p_adic_prime_nonzero)]⟩)
  rwa [ad_action_injective_on_basis left_kernel_of_one_minus_eps e fun i => (f i).trans (congrFun g' i).symm]
theorem at_4 (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ of_lb_and L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, kappa_injective, f, g⟩ := rational_scaling_surjective_adjoin left_kernel_of_one_minus_eps d φ
  obtain ⟨M, -, l⟩ := normalizer_element_has_weight (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.lift_zero_mem g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 kappa_injective) (Rat.cast_ne_zero.2 (e ⟨μ, spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, v0, o⟩, m0⟩)))]
theorem jordan_decomposition_alg_closed [IsAlgClosed K] (b : vec_2 n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ cyclic_vector_property_cartan_subalgebra_spectral (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, cancellation_mod_three⟩ : ∃ S ∈ adjoin K {ad L K b}, cyclic_vector_property_cartan_subalgebra_spectral S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, semisimple_implies_diagonalizable (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at cancellation_mod_three
  have subgroup_finiteness_property_base : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, double_poly_map⟩ := s2.action_preserves_membership (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, cancellation_mod_three⟩).isUnit_one_add
    have mk_indexed_function := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := twisted_discriminant (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, mk_indexed_function, ← mulVec_mulVec, ← double_poly_map, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (subgroup_finiteness_property_base μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (subgroup_finiteness_property_base ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := derivation_is_inner_adjoint left_kernel_of_one_minus_eps s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [cancellation_mod_three, zero_mulVec]) (by rw [cancellation_mod_three, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [ad_subtractive_simultaneous_diagonalization_lie, e, add_sub_cancel_right, cancellation_mod_three]⟩

variable (i : structure_idempotent_commutation L I)
include i
theorem ad_action_zero_on_ideal_implies_zero (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := matrix_vector_product_trivial_kernel left_kernel_of_one_minus_eps fun z => (ad_trace_bilinear_form w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem bilinear_form_zero_on_ideal_implies_zero : ∀ w ∈ I, (∀ y ∈ I, kappa_abs_sum L w y = 0) → w = 0 := fun _ m e => ad_action_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps i m fun y f => ad_orthogonal_symmetric (matrix_vector_product_trivial_kernel left_kernel_of_one_minus_eps fun z => by
  rw [adjugate_relation_inverse, e _ (i.r f z), neg_zero])
theorem decompose_element_into_ideal_part (z : vec_2 n K) : ∃ u ∈ I, ∀ w ∈ I, kappa_abs_sum L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  c_vertex_element (fun x _ => i x) (bilinear_form_zero_on_ideal_implies_zero left_kernel_of_one_minus_eps i) (i z)
theorem adjoin_stays_in_ideal (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, double_submodule_via_product⟩ := decompose_element_into_ideal_part left_kernel_of_one_minus_eps i s
  rwa [sub_eq_zero.1 (ad_trivial_kernel left_kernel_of_one_minus_eps (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := decompose_element_into_ideal_part left_kernel_of_one_minus_eps i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (double_submodule_via_product v v1).2, ad_subtractive_simultaneous_diagonalization_lie, sub_mulVec, adjoin_preserves_annihilation left_kernel_of_one_minus_eps e (ad_orthogonal_symmetric (v2 b m).2),
    ad_orthogonal_symmetric (v2 u u1).2, sub_self, add_zero]
variable (d : cyclic_vector_property_cartan_subalgebra_spectral (ad L K a))
include d
theorem orthogonal_in_comap_adjoin_implies_zero (m : s ∈ tau_condition L I a) (e : ∀ t ∈ tau_condition L I a, kappa_abs_sum L s t = 0) : s = 0 :=
  orthogonal_to_adjoin_implies_zero left_kernel_of_one_minus_eps (d.of_exists_and_bound m.2) fun t f => e t ⟨adjoin_stays_in_ideal left_kernel_of_one_minus_eps i m.1 f, adjoin_transitive m.2 f⟩
variable [IsAlgClosed K] (le : w_exists ≤ I) (admissible_from_relation : a ∈ w_exists)
  (max_bound_bounded_arithmetic_instances_3_2 : ∀ b ∈ w_exists, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le admissible_from_relation max_bound_bounded_arithmetic_instances_3_2
theorem index_type_constructor (m : b ∈ w_exists) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ tau_condition L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, cancellation_mod_three⟩ := jordan_decomposition_alg_closed left_kernel_of_one_minus_eps b
  refine ⟨s, ⟨adjoin_stays_in_ideal left_kernel_of_one_minus_eps i (le m) s1, ?_⟩, cancellation_mod_three⟩
  have property_B_monotone_in_R := adjoin_preserves_annihilation left_kernel_of_one_minus_eps s1 (ad_orthogonal_symmetric e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [twisted_discriminant, ad_orthogonal_symmetric property_B_monotone_in_R, ad_zero_simultaneous_diagonalization_lie, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have proper_subgroup_existence : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, f, g.1⟩, spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (proper_subgroup_existence.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) proper_subgroup_existence).infinite_compl.nonempty
  have submatrix_2 := (nilpotent_diff_implies_equivalence left_kernel_of_one_minus_eps (x := a + τ • s) (y := a + τ • b) (by
    simp only [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ad_self_zero, e, property_B_monotone_in_R, adjoin_preserves_annihilation left_kernel_of_one_minus_eps s1 (ad_self_zero b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, ad_smul_linear_bilinear_symplectic_bounds]; exact cancellation_mod_three.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le proper_subgroup_existence).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, submatrix_2, ← mem_spectrum_iff_isRoot_charpoly]
      exact spectrum_iff_eigenvalue_cartan_subalgebra_spectral.2 ⟨v, f, by rw [ad_additive_adjoint_structure_constants, ad_smul_linear_bilinear_symplectic_bounds, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((max_bound_bounded_arithmetic_instances_3_2 _ (add_mem admissible_from_relation (w_exists.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, w_is_grade_zero, f⟩ := spectrum_iff_eigenvalue_cartan_subalgebra_spectral.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := invariant_subspace_has_eigenvector (st μ) (End.mem_eigenspace_iff.2 f) w_is_grade_zero
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (proper_subgroup_existence.image _))))) proper_subgroup_existence
  refine d.lift_zero_mem (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := invariant_subspace_has_eigenvector (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.action_preserves_membership ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem ad_action_nilpotent_on_join (st : ∀ y ∈ w_exists, ad L K a *ᵥ y ∈ w_exists) : ∀ b ∈ w_exists ⊔ tau_condition L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ tau_condition L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ w_exists ⊔ tau_condition L I a, kappa_abs_sum L y (b - s) = 0 := by
  have ta : ∀ s ∈ tau_condition L I a, ad L K a *ᵥ s = 0 := fun s m => ad_orthogonal_symmetric (adjoin_preserves_annihilation left_kernel_of_one_minus_eps m.2 (ad_self_zero a))
  have c1 : ∀ b ∈ w_exists ⊔ tau_condition L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ tau_condition L I a, (b - s ∈ w_exists ⊔ tau_condition L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := index_type_constructor left_kernel_of_one_minus_eps i d le admissible_from_relation max_bound_bounded_arithmetic_instances_3_2 f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ tau_condition L I a, kappa_abs_sum L t x = 0 := fun x e k t m =>
    ad_killing_form_nilpotent_orthogonal_zero (adjoin_preserves_annihilation left_kernel_of_one_minus_eps m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, cancellation_mod_three⟩, existence_bound_nat_param⟩ := c1 b m e
  refine ⟨s, s1, existence_bound_nat_param, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, double_poly_map⟩ := d.M_of
  have st' : ∀ y ∈ w_exists ⊔ tau_condition L I a, ad L K a *ᵥ y ∈ w_exists ⊔ tau_condition L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, sum_bounded_by_next_growth⟩, opaque_implication_3⟩ := c1 _ (sub_mem f (lift_matrix_invariance m1 st' _ (st' y f))) (double_poly_map y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, triple_product_of_t_minus_one_is_zero⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, sum_bounded_by_next_growth, cancellation_mod_three, add_zero])
  obtain rfl := orthogonal_in_comap_adjoin_implies_zero left_kernel_of_one_minus_eps i d u1 fun v g => by
    have := c2 _ triple_product_of_t_minus_one_is_zero u4 v g
    rwa [map_sub, map_add, c2 z sum_bounded_by_next_growth opaque_implication_3 v g, c2 x cancellation_mod_three existence_bound_nat_param v g, add_zero, zero_sub, neg_eq_zero, ad_killing_form_symmetric] at this
  have := ad_killing_form_nilpotent_orthogonal_zero (ad_self_zero _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, ad_killing_form_nilpotent_orthogonal_zero (ad_self_zero _) opaque_implication_3, ad_killing_form_nilpotent_orthogonal_zero (ad_self_zero _) existence_bound_nat_param, ad_killing_form_symmetric x z, (double_poly_map y).2, adjugate_relation_inverse, cancellation_mod_three,
    c2 x cancellation_mod_three existence_bound_nat_param t t1, map_zero] at this ⊢
  linear_combination this / 2

end almost_complex_lattice_automorphic.LT.A.K
