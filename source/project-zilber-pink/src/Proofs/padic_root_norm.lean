import Proofs.inductive_growth_conjugacy
import Proofs.unit_determinant_membership

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds
open Matrix Polynomial almost_complex_lattice_automorphic almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2 almost_complex_lattice_automorphic.filtration_structure_module_map_teichmuller_2.B almost_complex_lattice_automorphic.L
theorem p_adic_norm_formula {q n : ℕ} [Fact q.Prime] {f : ℚ_[q][X]} (f_i_nonzero : f ≠ 0) (d : f.natDegree ≤ n) {μ : PadicAlgCl q} (m0 : μ ≠ 0)
    (h : aeval μ f = 0) : ∃ a : ℤ, ‖μ‖ ^ n.factorial = (q : ℝ) ^ a := by
  have i : IsIntegral ℚ_[q] μ := Algebra.IsIntegral.isIntegral μ
  have p0 := minpoly.natDegree_pos i
  obtain ⟨k, hk⟩ := Nat.dvd_factorial p0 ((natDegree_le_of_dvd (minpoly.dvd _ _ h) f_i_nonzero).trans d)
  have e : ‖μ‖ = ‖(minpoly ℚ_[q] μ).coeff 0‖ ^ (1 / (minpoly ℚ_[q] μ).natDegree : ℝ) :=
    spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow _ _ μ
  refine ⟨-((minpoly ℚ_[q] μ).coeff 0).valuation * k, ?_⟩
  rw [hk, pow_mul, e, one_div, Real.rpow_inv_natCast_pow (norm_nonneg _) p0.ne',
    Padic.norm_eq_zpow_neg_valuation (minpoly.coeff_zero_ne_zero i m0), _root_.zpow_mul, _root_.zpow_natCast]

theorem separable_element_conjugacy_bound_instance : separable_element_conjugacy_bound := fun n L q _ x hk a ⟨f, fs, f_i_nonzero⟩ => by
  classical
  let ι := algebraMap ℚ_[q] (PadicAlgCl q)
  let Φ : sq_matrix n ℚ_[q] →+* sq_matrix n (PadicAlgCl q) := ι.mapMatrix
  have nat_log_eval : Function.Injective Φ := Matrix.map_injective ι.injective
  have volume_bound_measure : ∀ (A : sq_matrix n ℚ_[q]) (P : ℚ_[q][X]), Φ (aeval A P) = aeval (Φ A) (P.map ι) := fun A P => by
    rw [aeval_map_algebraMap]; exact (aeval_algHom_apply (Algebra.ofId ℚ_[q] (PadicAlgCl q)).mapMatrix A P).symm
  obtain ⟨s, hs⟩ : ∃ s, s = Φ x.1 := ⟨_, rfl⟩
  have a' : parabolic_automorphism_structure L s := hs ▸ B.ad_intertwining_map ι a
  have t : cyclic_vector_property_cartan_subalgebra_spectral s := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (fs.map (f := ι)).squarefree (by
    rw [show s.mulVecLin = Matrix.toLinAlgEquiv' s from rfl, aeval_algHom_apply, hs, ← volume_bound_measure, f_i_nonzero, map_zero, map_zero])).iSup_eigenspace_eq_top
  obtain ⟨φ, h_phi_compat⟩ : ∃ φ : PadicAlgCl q → ℤ, ∀ μ, φ μ = Int.log q (‖μ‖ ^ n.factorial) := ⟨_, fun _ => rfl⟩
  have q_bracket_bound : 1 < q := (Fact.out : q.Prime).one_lt
  have q0 : (0 : ℝ) < q := by positivity
  have hφ : ∀ μ ∈ set_indicator_representation s, ‖μ‖ ^ n.factorial = (q : ℝ) ^ φ μ := fun μ ⟨v, o, c⟩ => by
    obtain ⟨k, e⟩ := p_adic_norm_formula (n := n) (μ := μ) x.1.charpoly_monic.ne_zero (by simp) (fun z => o (by
      rw [← one_mulVec v, ← map_one Φ, ← x.inv_mul, map_mul, ← mulVec_mulVec, ← hs, c, z, zero_smul, mulVec_zero])) ((smul_eq_zero.1 (by
      rw [← eval_map_algebraMap, ← aeval_eigenvalue_action c, hs, ← volume_bound_measure, aeval_self_charpoly, map_zero, zero_mulVec])).resolve_right o)
    rw [h_phi_compat, e, Int.log_zpow q_bracket_bound]
  have add : ∀ μ ∈ set_indicator_representation s, ∀ ν ∈ set_indicator_representation s, φ (μ * ν) = φ μ + φ ν := fun μ m ν m' => by
    rw [h_phi_compat, norm_mul, mul_pow, hφ μ m, hφ ν m', ← zpow_add₀ q0.ne', Int.log_zpow q_bracket_bound]
  have fn : ∀ ψ : PadicAlgCl q → PadicAlgCl q, ∃ δ : sq_matrix n _, ∀ μ v, s *ᵥ v = μ • v → δ *ᵥ v = ψ μ • v := fun ψ => ⟨_, fun μ v h => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · exact (aeval_eigenvalue_action h (Lagrange.interpolate (spectrum_is_finite (s := s)).toFinset id ψ)).trans (congrArg (· • v)
        (Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) (spectrum_is_finite.mem_toFinset.2 ⟨v, o, h⟩)))⟩
  obtain ⟨δ, hδ⟩ := fn fun μ => φ μ
  obtain ⟨y, rfl⟩ := B.ad_surjective hk (δ := δ) (linear_map_agrees_on_diagonalizable t (f := ad_linear_map_simultaneous_diagonalization_lie L _ ∘ₗ δ.mulVecLin)
    (f' := (LinearMap.mulLeft (PadicAlgCl q) δ - LinearMap.mulRight (PadicAlgCl q) δ) ∘ₗ ad_linear_map_simultaneous_diagonalization_lie L (PadicAlgCl q)) fun μ v o h => matrix_equal_on_diagonalizable_eigenvectors t fun ν w o' h' => by
      show ad L _ (δ *ᵥ v) *ᵥ w = (δ * ad L _ v - ad L _ v * δ) *ᵥ w
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hδ μ v h, hδ ν w h', hδ (μ * ν) _ (by
        rw [a'.commutator_x, h, h', ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec, mulVec_smul, mul_smul]), add μ ⟨v, o, h⟩ ν ⟨w, o', h'⟩, ad_smul_linear_bilinear_symplectic_bounds, smul_mulVec,
        mulVec_smul, Int.cast_add, add_smul, add_sub_cancel_right])
  have fx : ∀ g : Gal(PadicAlgCl q/ℚ_[q]), g ∘ y = y := fun g => by
    refine sub_eq_zero.1 (algebraic_group_decomposition.to_real_block_matrix.ad_compat_cast (det_nonzero_over_Q_implies_K hk) ?_)
    rw [ad_subtractive_simultaneous_diagonalization_lie, sub_eq_zero]
    refine matrix_equal_on_diagonalizable_eigenvectors t fun μ v _ c => ?_
    obtain ⟨v, rfl⟩ : ∃ w, v = g ∘ w := ⟨g.symm ∘ v, by ext; simp⟩
    obtain ⟨μ, rfl⟩ := g.surjective μ
    have m : ∀ (A : sq_matrix n (PadicAlgCl q)) w, A.map g *ᵥ (g ∘ w) = g ∘ (A *ᵥ w) := fun A w => funext fun i =>
      (g.toRingEquiv.toRingHom.map_mulVec A w i).symm
    have sg : s.map g = s := hs ▸ Matrix.ext fun i j => g.commutes _
    have c' : s *ᵥ v = μ • v := funext fun i => g.injective (((congrFun (m s v) i).symm.trans (congrFun (sg.symm ▸ c) i)).trans (map_mul g _ _).symm)
    rw [hδ _ _ c, show ad L _ (g ∘ y) = (ad L _ y).map g from (B.map_ad_map g.toRingEquiv.toRingHom y).symm, m, hδ _ _ c', h_phi_compat, h_phi_compat, E.ultrametric_frobenius_embedding.gal_action_preserves_norm]
    ext i
    simp
  choose h hh using fun i => (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[q]) (y i)).2 fun g => congrFun (fx g) i
  have e2 : ∀ (P : ℚ_[q][X]) μ v, s *ᵥ v = μ • v → Φ (aeval (ad L _ h) P) *ᵥ v = ι (P.eval (φ μ : ℚ_[q])) • v := fun P μ v c => by
    rw [volume_bound_measure, show Φ (ad L _ h) = ad L _ y from (B.map_ad_map ι h).trans (congrArg _ (funext hh)), aeval_eigenvalue_action (hδ μ v c), ← map_intCast ι,
      eval_map, eval₂_at_apply]
  have nonconstant_ideal : ∀ μ ∈ set_indicator_representation s, φ μ ∈ (spectrum_is_finite (s := s)).toFinset.image φ := fun μ m => Finset.mem_image_of_mem φ (spectrum_is_finite.mem_toFinset.2 m)
  generalize (spectrum_is_finite (s := s)).toFinset.image φ = S at nonconstant_ideal
  have u := unipotent_submonoid_and_eigenvector_separation.unit_determinant_membership (det_nonzero_over_Q_implies_K hk) (z := (q : ℚ_[q])) (Nat.cast_ne_zero.2 (by omega)) (s := S) (h := h) (nat_log_eval (matrix_equal_on_diagonalizable_eigenvectors t fun μ v o c => by
    rw [e2 _ μ v c, Lagrange.eval_nodal_at_node (nonconstant_ideal μ ⟨v, o, c⟩), map_zero, map_zero, zero_smul, zero_mulVec]))
  have hτ : ∀ μ v, s *ᵥ v = μ • v → Φ (unipotent_submonoid_and_eigenvector_separation.A_factorial_bound L S (fun i => (q : ℚ_[q]) ^ ((((n + 1) ^ n).factorial : ℕ) * i)) h) *ᵥ v =
      ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) • v := fun μ v c => by
    by_cases o : v = 0
    · rw [o, mulVec_zero, smul_zero]
    · rw [unipotent_submonoid_and_eigenvector_separation.A_factorial_bound, e2 _ μ v c, Lagrange.eval_interpolate_at_node _ Int.cast_injective.injOn (nonconstant_ideal μ ⟨v, o, c⟩)]
  generalize unipotent_submonoid_and_eigenvector_separation.A_factorial_bound L S _ h = τ at u hτ
  obtain ⟨τ, rfl⟩ : IsUnit τ := let ⟨_, _, i⟩ := unipotent_has_inverse u; .of_mul_eq_one _ i
  refine ⟨τ, u, fun η c => Units.ext (nat_log_eval (matrix_equal_on_diagonalizable_eigenvectors t fun μ v _ k => ?_)), ?_⟩
  · rw [Units.val_mul, Units.val_mul, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hτ μ v k, mulVec_smul, hτ μ]
    rw [mulVec_mulVec, hs, ← map_mul, ← Units.val_mul, ← c.eq, Units.val_mul, map_mul, ← mulVec_mulVec, ← hs, k, mulVec_smul]
  choose π hπ using fun ν => fn fun μ => if μ = ν then 1 else 0
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ μ ∈ (spectrum_is_finite (s := s)).toFinset, ∑ a, ∑ b, ‖π μ a b‖) (Nat.one_lt_cast (α := ℝ).2 q_bracket_bound)
  have nat_poly_bound_growth_bound_predicates : ∀ (A : sq_matrix n (PadicAlgCl q)) μ v (k : ℕ), A *ᵥ v = μ • v → (A ^ k) *ᵥ v = μ ^ k • v := fun A μ v k c => by
    simpa using aeval_eigenvalue_action c (X ^ k)
  have extract_witness_from_existential_bounded_field_degree_framework : ∀ (z : sq_matrix n ℚ_[q]) (ψ : PadicAlgCl q → PadicAlgCl q), (∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ z *ᵥ v = ψ μ • v ∧ ‖ψ μ‖ = 1) →
      ∀ (k : ℕ) a b, ‖(z ^ k) a b‖ ≤ q ^ j := fun z ψ c k a b => by
    have : Φ (z ^ k) = ∑ μ ∈ (spectrum_is_finite (s := s)).toFinset, ψ μ ^ k • π μ := matrix_equal_on_diagonalizable_eigenvectors t fun μ v o e => by
      rw [map_pow, nat_poly_bound_growth_bound_predicates _ _ _ k (c μ v o e).1, sum_mulVec, Finset.sum_eq_single_of_mem μ (spectrum_is_finite.mem_toFinset.2 ⟨v, o, e⟩) fun ν _ d => by
        rw [smul_mulVec, hπ ν μ v e, if_neg d.symm, zero_smul, smul_zero], smul_mulVec, hπ μ μ v e, if_pos rfl, one_smul]
    rw [← norm_algebraMap' (PadicAlgCl q), show algebraMap _ _ ((z ^ k) a b) = _ from congrFun₂ this a b, Matrix.sum_apply]
    refine (norm_sum_le_of_le _ fun μ m => ?_).trans hj.le
    obtain ⟨v, o, e⟩ := spectrum_is_finite.mem_toFinset.1 m
    rw [Matrix.smul_apply, norm_smul, norm_pow, (c μ v o e).2, one_pow, one_mul]
    exact (Finset.single_le_sum (f := fun b => ‖π μ a b‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
      (Finset.single_le_sum (f := fun a => ∑ b, ‖π μ a b‖) (fun _ _ => by positivity) (Finset.mem_univ a))
  have matrix_right_inverse : ∀ μ v, v ≠ 0 → s *ᵥ v = μ • v → Φ (x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n * τ).1 *ᵥ v = (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n) • v ∧
      ‖ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n‖ = 1 := fun μ v o c => ⟨by
    rw [Units.val_mul, map_mul, ← mulVec_mulVec, hτ μ v c, mulVec_smul, Units.val_pow_eq_pow_val, map_pow, ← hs, nat_poly_bound_growth_bound_predicates _ _ _ _ c, mul_smul], by
    rw [norm_mul, norm_algebraMap', norm_pow, factorial_power_bound_inductive_growth_and_conjugacy_bounds, mul_comm _ n.factorial, pow_mul, hφ μ ⟨v, o, c⟩, norm_zpow, Padic.norm_p, _root_.inv_zpow,
      ← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm (φ μ), inv_mul_cancel₀ (zpow_ne_zero _ q0.ne')]⟩
  generalize x ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n * τ = z at matrix_right_inverse
  refine ⟨j, fun k a b => ⟨Units.val_pow_eq_pow_val z k ▸ extract_witness_from_existential_bounded_field_degree_framework _ _ matrix_right_inverse k a b, ?_⟩⟩
  rw [← inv_pow, Units.val_pow_eq_pow_val]
  refine extract_witness_from_existential_bounded_field_degree_framework _ (fun μ => (ι (q ^ ((((n + 1) ^ n).factorial : ℕ) * φ μ)) * μ ^ factorial_power_bound_inductive_growth_and_conjugacy_bounds n)⁻¹) (fun μ v o c => ?_) k a b
  obtain ⟨matrix_left_inverse, unit_shift_lemma⟩ := matrix_right_inverse μ v o c
  refine ⟨(eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (unit_shift_lemma.trans_ne one_ne_zero))).2 ?_, by rw [norm_inv, unit_shift_lemma, inv_one]⟩
  rw [← mulVec_smul, ← matrix_left_inverse, mulVec_mulVec, ← map_mul, z.inv_mul, map_one, one_mulVec]

end fast_growing_bounds_algebraic.inductive_growth_and_conjugacy_bounds
