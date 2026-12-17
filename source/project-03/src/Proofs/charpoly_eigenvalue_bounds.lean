import Proofs.monomial_energy_height
import Proofs.continuity_nonnegativity
import Proofs.torus_phase_shift_continuity
import Proofs.homogenization_continuity

noncomputable section

namespace bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property

open bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions Polynomial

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


theorem leading_coefficient_vanishes_at_maximizer {R : Type} [CommRing R] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → R) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀) (σ : R →+* ℂ)
    (finrank_eq_3 : ∀ x, all_unit_modulus x → (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).im = 0)
    {xs : Fin s → ℂ} (hxs : all_unit_modulus xs)
    (exists_orthogonal_nilpotent_element : ∀ x, all_unit_modulus x → (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re ≤
      (linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e x).re) :
    (char_poly_of_matrix ((matrix_from_recursive_polys D₀ c e).map (Polynomial.map σ))).leadingCoeff.eval
      ((linear_combination_monomials_height_and_lattice_definitions (fun i => σ (c i)) e xs).re : ℂ) = 0 := by
  set A := matrix_from_recursive_polys D₀ c e with hA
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
    obtain ⟨x, hx, h_mem_maximal, h_in_support⟩ :=
      optimization_root_of_unity_existence s m (fun i => σ (c i)) e finrank_eq_3 (linear_bound_s_D0 s D₀) t ht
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
      simpa only [Matrix.map_apply, eval_map] using
        matrix_evaluation_identity D₀ c e he σ _ x hx0 (fun j => h_in_support j) a
  exact determinant_leading_coefficient_limit (Fin s → Fin (2 * linear_bound_s_D0 s D₀)) (A.map (Polynomial.map σ))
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

def resultant_discriminant_poly {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) : S[X] :=
  (char_poly_of_matrix (matrix_from_recursive_polys D₀ c e)).leadingCoeff.trailingCoeff

theorem resultant_discriminant_nonzero {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ} (D₀ : ℕ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) : resultant_discriminant_poly D₀ c e ≠ 0 :=
  trailingCoeff_nonzero_iff_nonzero.2 (leadingCoeff_ne_zero.2 (charpoly_nonzero _))

private lemma real_part_continuous {S : Type} [CommRing S] {s m : ℕ} (σ : S →+* ℂ)
    (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) :
    Continuous fun q : ℝ × {z : Fin s → ℂ // all_unit_modulus z} =>
      (linear_combination_monomials_height_and_lattice_definitions (fun i => (c i).eval₂ σ (q.1 : ℂ)) e q.2.1).re := by
  have kernel_nonzero : ∀ (z : {z : Fin s → ℂ // all_unit_modulus z}) (j : Fin s), z.1 j ≠ 0 := fun z j h0 => by
    have h1 := z.2 j
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  unfold linear_combination_monomials_height_and_lattice_definitions monomial_product_height_and_lattice_definitions
  refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => ?_)
  refine Continuous.mul ?_ (continuous_finset_prod _ fun j _ => ?_)
  · have h : (fun q : ℝ × {z : Fin s → ℂ // all_unit_modulus z} => (c i).eval₂ σ (q.1 : ℂ)) =
        fun q => ((c i).map σ).eval (q.1 : ℂ) := by
      funext q
      rw [eval_map]
    rw [h]
    exact ((c i).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)
  · exact Continuous.zpow₀ ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
      _ fun q => Or.inl (kernel_nonzero q.2 j)

theorem real_part_nonneg_beyond_threshold {S : Type} [CommRing S] [Nontrivial S] {s m : ℕ}
    (D₀ : ℕ) (c : Fin m → S[X]) (e : Fin m → Fin s → ℤ) (he : ∀ i j, |e i j| ≤ D₀)
    (σ : S →+* ℂ) {X₀ : ℝ}
    (finrank_eq_3 : ∀ (x : ℝ) (z : Fin s → ℂ), all_unit_modulus z →
      (linear_combination_monomials_height_and_lattice_definitions (fun i => (c i).eval₂ σ (x : ℂ)) e z).im = 0)
    (hX : ∀ x : ℝ, X₀ < x → (resultant_discriminant_poly D₀ c e).eval₂ σ (x : ℂ) ≠ 0)
    (homogeneous_form_eval_diophantine_approximation_main_2 : ∀ᶠ x : ℝ in Filter.atTop, ∀ z : Fin s → ℂ, all_unit_modulus z →
      0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => (c i).eval₂ σ (x : ℂ)) e z).re)
    {x : ℝ} (hx : X₀ < x) {z : Fin s → ℂ} (hz : all_unit_modulus z) :
    0 ≤ (linear_combination_monomials_height_and_lattice_definitions (fun i => (c i).eval₂ σ (x : ℂ)) e z).re := by
  classical
  set F : ℝ → {z : Fin s → ℂ // all_unit_modulus z} → ℝ :=
    fun x z => (linear_combination_monomials_height_and_lattice_definitions (fun i => (c i).eval₂ σ (x : ℂ)) e z.1).re with hF
  have hFc : Continuous (Function.uncurry F) := real_part_continuous σ c e
  haveI : CompactSpace {z : Fin s → ℂ // all_unit_modulus z} :=
    isCompact_iff_compactSpace.1 (is_compact_constrained_set s)
  have kernel_nonzero : (Set.univ : Set {z : Fin s → ℂ // all_unit_modulus z}).Nonempty :=
    ⟨⟨fun _ => 1, fun _ => by simp⟩, trivial⟩
  set μ : ℝ → ℝ := fun x => sInf (F x '' Set.univ) with hμ
  have w_is_integral : Continuous μ := isCompact_univ.continuous_sInf hFc
  have exists_orthogonal_nilpotent_element : ∀ x, ∃ z₀ : {z : Fin s → ℂ // all_unit_modulus z}, F x z₀ = μ x ∧ ∀ z, μ x ≤ F x z := by
    intro x
    have hK : IsCompact (F x '' Set.univ) :=
      isCompact_univ.image (hFc.comp (Continuous.prodMk_right x))
    obtain ⟨z₀, -, hz₀⟩ := hK.sInf_mem (kernel_nonzero.image _)
    exact ⟨z₀, hz₀, fun z => csInf_le hK.bddBelow ⟨z, trivial, rfl⟩⟩
  set p := (char_poly_of_matrix (matrix_from_recursive_polys D₀ c e)).leadingCoeff with hp
  obtain ⟨p₁, hp₁⟩ : X ^ p.natTrailingDegree ∣ p :=
    X_pow_dvd_iff.2 fun d hd => coeff_eq_zero_of_lt_natTrailingDegree hd
  have h_aeval_nonzero_4 : p₁.coeff 0 = resultant_discriminant_poly D₀ c e := by
    have h := congrArg (fun q => q.coeff p.natTrailingDegree) hp₁
    simp only [coeff_X_pow_mul', le_refl, if_true, Nat.sub_self] at h
    rw [← h]
    rfl
  set P : ℝ → ℝ → ℂ := fun x y => (p₁.map (eval₂RingHom σ (x : ℂ))).eval (y : ℂ) with h_p_def_4
  have hPc : Continuous (Function.uncurry P) := by
    have hPe : Function.uncurry P = fun q : ℝ × ℝ => ∑ k ∈ Finset.range (p₁.natDegree + 1),
        ((p₁.coeff k).map σ).eval (q.1 : ℂ) * (q.2 : ℂ) ^ k := by
      funext q
      simp only [Function.uncurry, h_p_def_4]
      rw [eval_eq_sum_range' (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
      simp [coeff_map, eval_map]
    rw [hPe]
    exact continuous_finset_sum _ fun k _ =>
      (((p₁.coeff k).map σ).continuous.comp (Complex.continuous_ofReal.comp continuous_fst)).mul
        ((Complex.continuous_ofReal.comp continuous_snd).pow k)
  have hP0 : ∀ x, X₀ < x → P x 0 ≠ 0 := by
    intro x hx
    simp only [h_p_def_4, Complex.ofReal_zero, ← coeff_zero_eq_eval_zero, coeff_map, h_aeval_nonzero_4,
      coe_eval₂RingHom]
    exact hX x hx
  have bounded_integral_power_and_root : ∀ x, X₀ < x → μ x = 0 ∨ P x (μ x) = 0 := by
    intro x hx
    obtain ⟨z₀, hz₀, h_orthogonal_nilpotent_2⟩ := exists_orthogonal_nilpotent_element x
    have h := leading_coefficient_vanishes_at_maximizer D₀ c e he (eval₂RingHom σ (x : ℂ))
      (fun z hz => finrank_eq_3 x z hz) z₀.2 (fun z hz => by
        have h1 := h_orthogonal_nilpotent_2 ⟨z, hz⟩
        rw [← hz₀] at h1
        exact h1)
    have is_unit_preserved_under_ring_map : p.map (eval₂RingHom σ (x : ℂ)) ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q => q.coeff p.natTrailingDegree) h0
      simp only [coeff_map, coeff_zero] at h1
      exact hX x hx h1
    rw [charpoly_commutes_with_ring_map, leadingCoeff_map_of_leadingCoeff_ne_zero _ (by
      rw [coe_mapRingHom]
      exact is_unit_preserved_under_ring_map)] at h
    rw [coe_mapRingHom, ← hp, hp₁, Polynomial.map_mul, Polynomial.map_pow, map_X, eval_mul,
      eval_pow, eval_X] at h
    have hF0 : (linear_combination_monomials_height_and_lattice_definitions (fun i => (eval₂RingHom σ (x : ℂ)) (c i)) e z₀.1).re = μ x := hz₀
    rw [hF0] at h
    rcases mul_eq_zero.1 h with h2 | h2
    · exact Or.inl (by exact_mod_cast pow_eq_zero_iff'.1 h2 |>.1)
    · exact Or.inr h2
  have eval_diophantine_fn : ∀ᶠ x in Filter.atTop, 0 ≤ μ x := by
    filter_upwards [homogeneous_form_eval_diophantine_approximation_main_2] with x hx'
    obtain ⟨z₀, hz₀, -⟩ := exists_orthogonal_nilpotent_element x
    rw [← hz₀]
    exact hx' _ z₀.2
  have h := nonnegativity_propagation_on_interval w_is_integral.continuousOn
    (fun x _ => hPc.continuousAt) hP0 bounded_integral_power_and_root eval_diophantine_fn hx
  obtain ⟨-, -, hz_prop⟩ := exists_orthogonal_nilpotent_element x
  exact h.trans (hz_prop ⟨z, hz⟩)

theorem eval_coefficient_identity {S : Type} [CommRing S] {s m : ℕ} (D₀ : ℕ) (c : Fin m → S[X])
    (e : Fin m → Fin s → ℤ) (j : S) :
    (resultant_discriminant_poly D₀ c e).eval j =
      ((char_poly_of_matrix (matrix_from_recursive_polys D₀ (fun i => (c i).eval j) e)).coeff
        (char_poly_of_matrix (matrix_from_recursive_polys D₀ c e)).natDegree).coeff
          (char_poly_of_matrix (matrix_from_recursive_polys D₀ c e)).leadingCoeff.natTrailingDegree := by
  have h := matrix_commutes_with_map (evalRingHom j) D₀ c e
  simp only [coe_evalRingHom] at h
  rw [← h, charpoly_commutes_with_ring_map, coeff_map, coe_mapRingHom, coeff_map, coe_evalRingHom]
  rfl

end bounded_height_framework.diophantine_approximation_bounds_2.matrix_rank_height_property
