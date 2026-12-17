module
public import Proofs.torsion_height_sign_consistency

@[expose] public section

namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField Polynomial

private lemma bounded_by_two_s {s : ℕ} (D : ℕ) {x : Fin s → ℂ} (hx : all_unit_modulus x) :
    |symmetric_power_sum_real D x| ≤ 2 * s := by
  unfold symmetric_power_sum_real
  calc |∑ j, (x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
      ≤ ∑ j, |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin s, (2 : ℝ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        calc |(x j ^ (D : ℤ) + x j ^ (-(D : ℤ))).re|
            ≤ ‖x j ^ (D : ℤ) + x j ^ (-(D : ℤ))‖ := Complex.abs_re_le_norm _
          _ ≤ ‖x j ^ (D : ℤ)‖ + ‖x j ^ (-(D : ℤ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_zpow, norm_zpow, hx j]; norm_num
    _ = 2 * s := by simp [mul_comm]

private lemma real_part_continuity {s m : ℕ} (c : Fin m → ℂ) (e : Fin m → Fin s → ℤ)
    {x : Fin s → ℂ} (hx : ∀ j, x j ≠ 0) :
    ContinuousAt (fun y => (linear_combination_monomials_height_and_lattice_definitions c e y).re) x := by
  unfold linear_combination_monomials_height_and_lattice_definitions monomial_product_height_and_lattice_definitions
  refine Complex.continuous_re.continuousAt.comp ?_
  refine tendsto_finsetSum _ fun i _ => ?_
  refine continuousAt_const.mul ?_
  refine tendsto_finsetProd _ fun j _ => ?_
  exact (continuous_apply j).continuousAt.zpow₀ _ (Or.inl (hx j))

private lemma is_compact_constrained_set (s : ℕ) : IsCompact {x : Fin s → ℂ | all_unit_modulus x} := by
  have h : {x : Fin s → ℂ | all_unit_modulus x} = Set.pi Set.univ (fun _ => Metric.sphere (0 : ℂ) 1) := by
    ext x
    simp [all_unit_modulus]
  rw [h]
  exact isCompact_univ_pi fun _ => isCompact_sphere 0 1

private lemma charpoly_eval_det_formula {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ[X])
    (y u : ℂ) : ((char_poly_of_matrix A).map (evalRingHom y)).eval u =
      (Matrix.of fun a b => (if a = b then y else 0) - (A a b).eval u).det := by
  have hC : (evalRingHom y).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := RingHom.ext fun z => by simp
  have h := RingHom.map_det ((evalRingHom u).comp (mapRingHom (evalRingHom y)))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : ℂ →+* ℂ[X]))
  unfold char_poly_of_matrix
  simp only [RingHom.coe_comp, Function.comp_apply, coe_evalRingHom, coe_mapRingHom] at h
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, RingHom.coe_comp,
    Function.comp_apply, coe_evalRingHom, coe_mapRingHom]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma charpoly_commutes_with_ring_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type}
    [Fintype ι] [DecidableEq ι] (A : Matrix ι ι R[X]) :
    char_poly_of_matrix (A.map (Polynomial.map f)) = (char_poly_of_matrix A).map (mapRingHom f) := by
  have hC : (mapRingHom f).comp (C : R →+* R[X]) = (C : S →+* S[X]).comp f :=
    RingHom.ext fun z => by simp
  have h := RingHom.map_det (mapRingHom (mapRingHom f))
    (Matrix.of fun a b => (if a = b then C X else 0) - (A a b).map (C : R →+* R[X]))
  rw [coe_mapRingHom] at h
  unfold char_poly_of_matrix
  rw [h]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp [Polynomial.map_map, hC]

private lemma charpoly_nonzero {R : Type} [CommRing R] [Nontrivial R] {ι : Type} [Fintype ι]
    [DecidableEq ι] (A : Matrix ι ι R[X]) : char_poly_of_matrix A ≠ 0 := by
  have h1 : (char_poly_of_matrix A).coeff 0 = (Matrix.of fun a b => (A a b).coeff 0).charpoly := by
    unfold char_poly_of_matrix
    rw [coeff_zero_eq_eval_zero, ← coe_evalRingHom, RingHom.map_det]
    unfold Matrix.charpoly
    congr 1
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
      Matrix.charmatrix_apply, Matrix.diagonal_apply]
    split_ifs <;> simp [eval_map, eval₂_at_zero]
  intro h0
  have h2 := (Matrix.charpoly_monic (Matrix.of fun a b => (A a b).coeff 0)).ne_zero
  rw [← h1, h0, coeff_zero] at h2
  exact h2 rfl

private lemma eigenvector_implies_charpoly_vanishes {s D : ℕ} (hD : 0 < D)
    (A : Matrix (Fin s → Fin (2 * D)) (Fin s → Fin (2 * D)) ℂ[X]) (u y : ℂ) (x : Fin s → ℂ)
    (hrel : ∀ a, ∑ b, (A a b).eval u * monomial_product_height_and_lattice_definitions x (centered_index_map D b) =
      y * monomial_product_height_and_lattice_definitions x (centered_index_map D a)) :
    ((char_poly_of_matrix A).map (evalRingHom y)).eval u = 0 := by
  rw [charpoly_eval_det_formula]
  refine Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun b => monomial_product_height_and_lattice_definitions x (centered_index_map D b), fun boolean_component_weight => ?_, ?_⟩
  · have h := congrFun boolean_component_weight (fun _ => ⟨D, by omega⟩)
    simp [centered_index_map, monomial_product_height_and_lattice_definitions] at h
  · ext a
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Pi.zero_apply, hrel a,
      sub_self]

theorem sign_dichotomy_unconditional : sign_dichotomy_implication := by
  intro split_structure mid_bound h_val_bound_7 h_intro_48 hRoot _ K _ _ σ s m D₀ h c e he hc finrank_eq_3
  have kernel_nonzero : ({x : Fin s → ℂ | all_unit_modulus x}).Nonempty := ⟨fun _ => 1, fun _ => by simp⟩
  have hcont : ContinuousOn (fun x => (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re)
      {x | all_unit_modulus x} :=
    continuousOn_of_forall_continuousAt fun x hx =>
      real_part_continuity _ e fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
  obtain ⟨xs, hxs, exists_orthogonal_nilpotent_element⟩ := (is_compact_constrained_set s).exists_isMinOn kernel_nonzero hcont
  rw [isMinOn_iff] at exists_orthogonal_nilpotent_element
  by_cases hpos : 0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re
  · exact Or.inl fun x hx => hpos.trans (exists_orthogonal_nilpotent_element x hx)
  right
  push Not at hpos
  refine ⟨xs, hxs, ?_⟩
  obtain ⟨A, auxiliary_result, h_height_bound_36, remaining_component⟩ := mid_bound K σ s m D₀ h c e he hc
  have discriminant_pos : 0 < linear_bound_s_D0 s D₀ := by simp [linear_bound_s_D0]
  have key : ∀ t : ℝ, 0 < t → ∃ x : Fin s → ℂ,
      (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re ∧
      (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re ≤
        (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re + 4 * s * t ∧
      (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).im = 0 ∧
      ((char_poly_of_matrix (A.map (Polynomial.map σ))).map
        (evalRingHom (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x))).eval
          (1 / ((t : ℂ) * (linear_bound_s_D0 s D₀ : ℂ))) = 0 := by
    intro t ht
    obtain ⟨x, hx, h_mem_maximal, h_in_support⟩ := split_structure s m (fun i => σ (c i)) e finrank_eq_3 (linear_bound_s_D0 s D₀) t ht
    refine ⟨x, exists_orthogonal_nilpotent_element x hx, ?_, finrank_eq_3 x hx, ?_⟩
    · have h1 := h_mem_maximal xs hxs
      have h2 := abs_le.mp (bounded_by_two_s (linear_bound_s_D0 s D₀) hx)
      have h3 := abs_le.mp (bounded_by_two_s (linear_bound_s_D0 s D₀) hxs)
      have h4 : symmetric_power_sum_real (linear_bound_s_D0 s D₀) xs - symmetric_power_sum_real (linear_bound_s_D0 s D₀) x ≤ 4 * s := by
        linarith [h2.1, h3.2]
      nlinarith [mul_le_mul_of_nonneg_left h4 ht.le]
    · refine eigenvector_implies_charpoly_vanishes discriminant_pos _ _ _ x fun a => ?_
      have hx0 : ∀ j, x j ≠ 0 := fun j h0 => by
        have h1 := hx j
        rw [h0, norm_zero] at h1
        exact zero_ne_one h1
      exact remaining_component _ x hx0 (fun j => h_in_support j) a
  have h_intro_97 := h_val_bound_7 (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (A.map (Polynomial.map σ))
    ((linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re : ℂ) fun ε hε U => by
      obtain ⟨V, hV⟩ : ∃ V : ℝ, V = |U| + 4 * s / ε + 1 := ⟨_, rfl⟩
      have norm_sum_positive : 0 < V := by rw [hV]; positivity
      have norm_quotient_ge_one : (1 : ℝ) ≤ (linear_bound_s_D0 s D₀ : ℝ) := by exact_mod_cast discriminant_pos
      obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 1 / ((linear_bound_s_D0 s D₀ : ℝ) * V) := ⟨_, rfl⟩
      have h_t_pos : 0 < t := by rw [ht]; positivity
      have t_times_bound_eq_one : t * ((linear_bound_s_D0 s D₀ : ℝ) * V) = 1 := by
        rw [ht]
        field_simp
      obtain ⟨x, h1, h2, h3, h4⟩ := key t h_t_pos
      refine ⟨1 / ((t : ℂ) * (linear_bound_s_D0 s D₀ : ℂ)), linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x, ?_, ?_,
        h4⟩
      · have hu : 1 / ((t : ℂ) * (linear_bound_s_D0 s D₀ : ℂ)) = ((V : ℝ) : ℂ) := by
          have hV' : V = 1 / (t * (linear_bound_s_D0 s D₀ : ℝ)) := by
            field_simp
            linarith
          rw [hV']
          push_cast
          rfl
        rw [hu, Complex.norm_real, Real.norm_eq_abs, abs_of_pos norm_sum_positive, hV]
        have : 0 ≤ 4 * (s : ℝ) / ε := by positivity
        linarith [le_abs_self U]
      · have hfx : linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x =
            ((linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re : ℂ) := by
          apply Complex.ext <;> simp [h3]
        rw [hfx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith)]
        have w_nhds_subset : ε * (4 * s / ε) = 4 * s := by field_simp
        have h_ball_subset_2 : 4 * (s : ℝ) < ε * V := by
          rw [hV]
          nlinarith [abs_nonneg U, mul_nonneg hε.le (abs_nonneg U)]
        have htV : t * V ≤ 1 := by
          nlinarith [mul_le_mul_of_nonneg_left norm_quotient_ge_one (mul_pos h_t_pos norm_sum_positive).le]
        nlinarith [mul_lt_mul_of_pos_right h_ball_subset_2 h_t_pos, mul_le_mul_of_nonneg_left htV hε.le]
  rw [charpoly_commutes_with_ring_map σ A, leadingCoeff_map_of_injective (map_injective σ σ.injective),
    coe_mapRingHom] at h_intro_97
  obtain ⟨hH, total_coeff_degree⟩ := h_intro_48 K (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (bound_s_D0 s D₀)
    (bound_s_m_D0_h s m D₀ h) A auxiliary_result h_height_bound_36
  have hcard : Fintype.card (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) = (2 * linear_bound_s_D0 s D₀) ^ s := by simp
  rw [hcard] at hH total_coeff_degree
  have hp : (char_poly_of_matrix A).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr (charpoly_nonzero A)
  have unique_derivation_implies_homogeneous_irreducibility : ((linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re : ℂ) ≠ 0 := by exact_mod_cast hpos.ne
  have hR := hRoot K σ (char_poly_of_matrix A).leadingCoeff _ hp (fun l => hH _ l) _ unique_derivation_implies_homogeneous_irreducibility h_intro_97
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hpos] at hR
  have hG : ((char_poly_of_matrix A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s) (bound_s_D0 s D₀) (bound_s_m_D0_h s m D₀ h)) ≤
      (bound_d_s_m_D0_h (Module.finrank ℚ K) s m D₀ h : ℝ) := by
    unfold bound_d_s_m_D0_h
    push_cast
    gcongr
    exact_mod_cast total_coeff_degree _
  have point_map_eval : 0 < ((char_poly_of_matrix A).leadingCoeff.natDegree + 1 : ℝ) * 3 ^ (2 * Module.finrank ℚ K *
      bound_N_T_hA ((2 * linear_bound_s_D0 s D₀) ^ s) (bound_s_D0 s D₀) (bound_s_m_D0_h s m D₀ h)) := by
    positivity
  have h1 := one_div_le_one_div_of_le point_map_eval hG
  rw [neg_div]
  linarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
