import Proofs.theta_function_lattice_3
import Proofs.integral_closure_analytic
import Proofs.ring_hom_algebraic_surj
import Proofs.theta_nonzero_density

namespace vanishing_ideal_cone_geometry

open Matrix MvPolynomial ring_automorphism_lifting.K
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ}

def main_arithmetic_geometry_results {k : Type} [NormedField k] (r : ℕ) (θ : pair_of_rational_vectors n → k) : Prop :=
  ∃ (j : ℕ) (C : ℝ), ∀ a b, r ^ (j + 1) • b ∈ integer_lattice_vanishing_ideal_cone_geometry n →
    ∃ b', r ^ j • b' ∈ integer_lattice_vanishing_ideal_cone_geometry n ∧ θ (a + b') ≠ 0 ∧ ‖θ (a + b)‖ ≤ C * ‖θ (a + b')‖

theorem mv_poly_eval_bounded_on_unit_ball {σ F k : Type} [Field F] [NormedField k] (e : F →+* k) (Q : MvPolynomial σ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : σ → F, (∀ i, ‖e (x i)‖ ≤ 1) → ‖e (aeval x Q)‖ ≤ C := by
  refine ⟨∑ d ∈ Q.support, ‖e (Q.coeff d)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _,
    fun x hx => ?_⟩
  rw [aeval_def, eval₂_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [map_mul, norm_mul, map_prod, norm_prod]
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => ?_)
  rw [map_pow, norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx i)

theorem coordinate_norm_ratio_bound {σ A F k : Type} [Fintype σ] [CommRing A] [Field F] [IsAlgClosed F]
    [NormedField k] (e : F →+* k) (e₀ : A →+* F) (S : Finset (MvPolynomial σ A)) (J : σ → Prop)
    (h : ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) →
      (∀ j, J j → x j = 0) → x = 0) :
    ∃ C : ℝ, ∀ x : σ → F, (∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0) → x ≠ 0 →
      ∀ i, ∃ j, J j ∧ x j ≠ 0 ∧ ‖e (x i)‖ ≤ C * ‖e (x j)‖ := by
  classical
  let Z : Set (σ → F) := {x | ∀ c : F, ∀ m ∈ S, eval₂ e₀ (fun i => c * x i) m = 0}
  let g : σ → MvPolynomial σ F := fun j => if J j then X j else 0
  have key : ∀ i, ∃ (E : ℕ) (Q : σ → MvPolynomial σ F), ∀ x ∈ Z,
      x i ^ E = ∑ j, aeval x (Q j) * if J j then x j else 0 := fun i => by
    have : (X i : MvPolynomial σ F) ∈ (vanishingIdeal F Z ⊔ Ideal.span (Set.range g)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := F)]
      intro x hx
      rw [h x (fun c m hm => ?_) fun j hj => ?_]
      · simp
      · have e1 : ∀ (m : MvPolynomial σ A) (y : σ → F), aeval y (eval₂ (C.comp e₀) (fun i => C c * X i) m :
            MvPolynomial σ F) = eval₂ e₀ (fun i => c * y i) m := fun m y => by
          induction m using MvPolynomial.induction_on with
          | C a => simp
          | add p q a b => simp only [eval₂_add, map_add, a, b]
          | mul_X p i a => simp only [eval₂_mul, eval₂_X, map_mul, a, aeval_C, aeval_X,
              Algebra.algebraMap_self, RingHom.id_apply]
        rw [← e1]
        exact hx _ (Ideal.mem_sup_left fun y hy => (e1 m y).trans (hy c m hm))
      · simpa [g, hj] using hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j, rfl⟩))
    obtain ⟨E, hE⟩ := this
    obtain ⟨β, hβ, y, hy, e1⟩ := Submodule.mem_sup.1 hE
    obtain ⟨Q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
    refine ⟨E, Q, fun x hx => ?_⟩
    have := congrArg (aeval x) e1
    rw [map_add, hβ x hx, zero_add, map_sum, map_pow, aeval_X] at this
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, g]
    split_ifs <;> simp
  choose E Q hQ using key
  choose c c0 hc using fun i j => mv_poly_eval_bounded_on_unit_ball e (Q i j)
  refine ⟨∑ i, ∑ j, c i j, fun x hx x0 i => ?_⟩
  have : Nonempty σ := ⟨i⟩
  obtain ⟨i₀, hi⟩ := Finite.exists_max fun i => ‖e (x i)‖
  obtain ⟨j₀, hj⟩ := Finite.exists_max fun j => ‖e (if J j then x j else 0)‖
  have n0 : 0 < ‖e (x i₀)‖ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 x0
    exact (norm_pos_iff.2 ((map_ne_zero e).2 ha)).trans_le (hi a)
  have x1 : x i₀ ≠ 0 := (map_ne_zero e).1 (norm_pos_iff.1 n0)
  have h1 := hQ i₀ (fun a => (x i₀)⁻¹ * x a) fun c m hm => by
    simpa only [mul_assoc] using hx (c * (x i₀)⁻¹) m hm
  simp only [inv_mul_cancel₀ x1, one_pow] at h1
  have h2 : ‖e (x i₀)‖ ≤ (∑ j, c i₀ j) * ‖e (if J j₀ then x j₀ else 0)‖ := by
    have := congrArg (fun z => ‖e (x i₀ * z)‖) h1
    simp only [mul_one, Finset.mul_sum, map_sum] at this
    rw [this, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [mul_left_comm, map_mul, norm_mul]
    refine mul_le_mul (hc _ _ _ fun a => ?_) (le_trans (le_of_eq ?_) (hj j)) (norm_nonneg _) (c0 _ _)
    · rw [map_mul, norm_mul, map_inv₀, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact hi a
    · split_ifs
      · rw [mul_inv_cancel_left₀ x1]
      · rw [mul_zero]
  by_cases left_kernel_of_one_minus_eps : J j₀
  · rw [if_pos left_kernel_of_one_minus_eps] at h2
    refine ⟨j₀, left_kernel_of_one_minus_eps, fun k => ?_, (hi i).trans (h2.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => ∑ j, c i j)
        (fun a _ => Finset.sum_nonneg fun b _ => c0 a b) (Finset.mem_univ i₀)) (norm_nonneg _)))⟩
    rw [k, map_zero, norm_zero, mul_zero] at h2
    exact h2.not_gt n0
  · rw [if_neg left_kernel_of_one_minus_eps, map_zero, norm_zero, mul_zero] at h2
    exact absurd n0 h2.not_gt

def pair_to_lattice_element (l : (n → ℤ) × (n → ℤ)) : pair_of_rational_vectors n := (fun i => l.1 i, fun i => l.2 i)

omit [Fintype n] [DecidableEq n] in
theorem mem_lattice_iff_pair {a : pair_of_rational_vectors n} : a ∈ integer_lattice_vanishing_ideal_cone_geometry n ↔ ∃ l, a = pair_to_lattice_element l := by
  constructor
  · rintro ⟨h1, h2⟩
    choose u hu using fun i => AddSubgroup.mem_zmultiples_iff.1 (h1 i trivial)
    choose v boolean_component_weight using fun i => AddSubgroup.mem_zmultiples_iff.1 (h2 i trivial)
    exact ⟨(u, v), Prod.ext (funext fun i => by simp [pair_to_lattice_element, ← hu])
      (funext fun i => by simp [pair_to_lattice_element, ← boolean_component_weight])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [pair_to_lattice_element]⟩, fun i _ => ⟨l.2 i, by simp [pair_to_lattice_element]⟩⟩

omit [Fintype n] [DecidableEq n] in
theorem norm_additive_on_lattice (a b : pair_of_rational_vectors n) : replace_form (a + b) = replace_form a + replace_form b := by
  ext i <;> simp [replace_form]

omit [Fintype n] [DecidableEq n] in
theorem norm_homogeneous_on_lattice (m : ℕ) (a : pair_of_rational_vectors n) : replace_form (m • a) = (m : ℝ) • replace_form a := by
  ext i <;> simp [replace_form]

omit [Fintype n] [DecidableEq n] in
theorem map_pair_preserves_structure (l : (n → ℤ) × (n → ℤ)) : replace_form (pair_to_lattice_element l) = energy_vector l := by
  ext i <;> simp [replace_form, pair_to_lattice_element, energy_vector]

omit [Fintype n] [DecidableEq n] in
theorem map_preserves_torsion_element {m : ℕ} (b : connected_decomposition_group_action n m) : replace_form (scaled_rational_vector_pair b) = scaled_base_point b := by
  ext i <;> simp [replace_form, scaled_rational_vector_pair, scaled_base_point]

omit [DecidableEq n] in
theorem symmetric_form_preserved_under_map (a b : pair_of_rational_vectors n) : sym (replace_form a) (replace_form b) = alternating_dot_product a b := by
  simp [sym, alternating_dot_product, replace_form, dotProduct]

omit [Fintype n] [DecidableEq n] in
theorem decomposition_of_scalar_multiple {m : ℕ} (hm : m ≠ 0) {b : pair_of_rational_vectors n} (h : m • b ∈ integer_lattice_vanishing_ideal_cone_geometry n) :
    ∃ (i : connected_decomposition_group_action n m) (l : (n → ℤ) × (n → ℤ)), b = scaled_rational_vector_pair i + pair_to_lattice_element l := by
  obtain ⟨l, hl⟩ := mem_lattice_iff_pair.1 h
  have m0 : (0 : ℤ) < m := by omega
  have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have key : ∀ (q : ℚ) (z : ℤ), m * q = z → ∃ (i : Fin m) (w : ℤ), q = (i : ℚ) / m + w := by
    intro q z e
    have h1 := Int.emod_nonneg z m0.ne'
    have h2 := Int.emod_lt_of_pos z m0
    refine ⟨⟨(z % m).toNat, by omega⟩, z / m, ?_⟩
    have h3 : (((z % m).toNat : ℕ) : ℚ) = (z % m : ℤ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
    have h4 : ((z % m : ℤ) : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast Int.emod_add_mul_ediv z m
    simp only [h3]
    field_simp
    linear_combination e - h4
  choose u u' hu using fun i => key (b.1 i) (l.1 i) (by
    simpa [pair_to_lattice_element] using congrFun (congrArg Prod.fst hl) i)
  choose v v' boolean_component_weight using fun i => key (b.2 i) (l.2 i) (by
    simpa [pair_to_lattice_element] using congrFun (congrArg Prod.snd hl) i)
  exact ⟨(u, v), (u', v'), Prod.ext (funext hu) (funext boolean_component_weight)⟩

theorem gaussian_shift_formula_vanishing_ideal_cone_geometry (h : symmetric_positive_definite_imaginary Ω) (x : V n) (l : (n → ℤ) × (n → ℤ)) :
    gaussian_lattice_product Ω (x + energy_vector l) = ex ((l.1 ⬝ᵥ l.2 : ℤ) - sym (energy_vector l) x) * gaussian_lattice_product Ω x := by
  have := congrFun (h.gaussian_shift_on_base l) x
  simp only [alg_ev_map, Pi.smul_apply, smul_eq_mul, Complex.ofReal_one, one_mul] at this
  refine mul_left_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals (sym (energy_vector l) x)) ?_
  rw [this, ← mul_assoc, ← complex_exp_add_complex_exponential_fundamentals, add_sub_cancel, complex_exp_integer_pi]

theorem root_of_unity_unit_norm_vanishing_ideal_cone_geometry (ι : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {k : Type} [NormedField k] (e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* k) (q : ℚ) :
    ∃ w, ι w = ex q ∧ ‖e w‖ = 1 := by
  have n0 : 2 * q.den ≠ 0 := mul_ne_zero two_ne_zero q.den_nz
  have h1 : ex q ^ (2 * q.den) = 1 := by
    rw [← complex_exp_two_mul_integer q.num, ex, ex, ← Complex.exp_nat_mul]
    congr 1
    have : (q.num : ℂ) = q * q.den := by exact_mod_cast (Rat.mul_den_eq_num q).symm
    rw [this]; push_cast; ring
  obtain ⟨w, hw⟩ := transfer_principle_families.integral_element_in_tensor_image ι (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0)
    (h1 ▸ isAlgebraic_one) : IsAlgebraic ℚ (ex q))
  refine ⟨w, hw, (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0).1 ?_⟩
  rw [← norm_pow, ← map_pow, show w ^ (2 * q.den) = 1 from ι.injective (by rw [map_pow, hw, h1, map_one]), map_one,
    norm_one]

omit [DecidableEq n] in
theorem compact_fundamental_domain_vanishing_ideal_cone_geometry : ∃ K : Set (V n), IsCompact K ∧ ∀ a, ∃ x ∈ K, ∃ l, a = x + energy_vector l := by
  refine ⟨Metric.closedBall 0 1, isCompact_closedBall _ _, fun a =>
    ⟨(fun i => Int.fract (a.1 i), fun i => Int.fract (a.2 i)), ?_,
      (fun i => ⌊a.1 i⌋, fun i => ⌊a.2 i⌋), by ext i <;> simp [energy_vector]⟩⟩
  have k : ∀ x : ℝ, ‖Int.fract x‖ ≤ 1 := fun x => by
    rw [Real.norm_of_nonneg (Int.fract_nonneg x)]; exact (Int.fract_lt_one x).le
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
  exact ⟨(pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _,
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => k _⟩

omit [DecidableEq n] in
theorem dense_torsion_image {r : ℕ} (hr : 2 ≤ r) : Dense (replace_form '' {b : pair_of_rational_vectors n | ∃ j, r ^ j • b ∈ integer_lattice_vanishing_ideal_cone_geometry n}) := by
  rw [Metric.dense_iff]
  intro a ε ε0
  have r1 : (1 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ε⁻¹ r1
  have m0 : (0 : ℝ) < (r : ℝ) ^ j := by positivity
  have poly_f : (r : ℚ) ≠ 0 := by positivity
  have key : ∀ x : ℝ, dist ((((⌊(r : ℝ) ^ j * x⌋ : ℚ) / r ^ j : ℚ) : ℝ)) x < ε := by
    intro x
    have h1 := Int.floor_le ((r : ℝ) ^ j * x)
    have h2 := Int.lt_floor_add_one ((r : ℝ) ^ j * x)
    push_cast
    rw [Real.dist_eq, show (⌊(r : ℝ) ^ j * x⌋ : ℝ) / r ^ j - x =
      (⌊(r : ℝ) ^ j * x⌋ - r ^ j * x) / r ^ j by field_simp, abs_div, abs_of_pos m0, div_lt_iff₀ m0]
    have := (inv_lt_iff_one_lt_mul₀' ε0).1 hj
    refine lt_of_le_of_lt (abs_le.2 ⟨?_, ?_⟩) this <;> linarith
  refine ⟨_, ?_, (fun i => (⌊(r : ℝ) ^ j * a.1 i⌋ : ℚ) / r ^ j,
    fun i => (⌊(r : ℝ) ^ j * a.2 i⌋ : ℚ) / r ^ j), ⟨j, mem_lattice_iff_pair.2
      ⟨(fun i => ⌊(r : ℝ) ^ j * a.1 i⌋, fun i => ⌊(r : ℝ) ^ j * a.2 i⌋), ?_⟩⟩, rfl⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [pair_to_lattice_element] <;> field_simp

theorem nonvanishing_gaussian_shift (h : symmetric_positive_definite_imaginary Ω) {r : ℕ} (hr : 2 ≤ r) :
    ∃ j, ∀ a : V n, ∃ b : pair_of_rational_vectors n, r ^ j • b ∈ integer_lattice_vanishing_ideal_cone_geometry n ∧ gaussian_lattice_product Ω (a + replace_form b) ≠ 0 := by
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := compact_fundamental_domain_vanishing_ideal_cone_geometry (n := n)
  have norm_ratio_bound_special := h.gaussians_is_gaussian.continuous_2
  have up : ∀ {i j : ℕ} {b : pair_of_rational_vectors n}, i ≤ j → r ^ i • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → r ^ j • b ∈ integer_lattice_vanishing_ideal_cone_geometry n := by
    intro i j b e hb
    rw [← Nat.sub_add_cancel e, pow_add, mul_smul]
    exact nsmul_mem hb _
  obtain ⟨j, hj⟩ := ceiling_quotient_formula.elim_directed_family_closed
    (fun j : ℕ => {a | ∀ b : pair_of_rational_vectors n, r ^ j • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → gaussian_lattice_product Ω (a + replace_form b) = 0})
    (fun j => by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (norm_ratio_bound_special.comp (continuous_id.add continuous_const)) continuous_const)
    (Set.disjoint_left.2 fun a _ ha => h.nonzero_complex_exponential_fundamentals (by
      have := Continuous.ext_on (dense_torsion_image (n := n) hr) (norm_ratio_bound_special.comp (continuous_const_add a))
        (continuous_const (y := 0)) (by
          rintro _ ⟨b, ⟨j, hb⟩, rfl⟩
          exact Set.mem_iInter.1 ha j b hb)
      funext x
      simpa using congrFun this (x - a)))
    (directed_of_isDirected_le fun i j e a ha b hb => ha b (up e hb))
  refine ⟨j, fun a => ?_⟩
  obtain ⟨x, hx, l, rfl⟩ := degree_formula_local_embedding_approximation a
  by_contra! H
  refine Set.disjoint_left.1 hj hx fun b hb => ?_
  have := H b hb
  rw [add_right_comm, gaussian_shift_formula_vanishing_ideal_cone_geometry h] at this
  exact (mul_eq_zero.1 this).resolve_left (complex_exp_ne_zero_complex_exponential_fundamentals _)

theorem gaussian_moment_identity (h : symmetric_positive_definite_imaginary Ω) (m : ℕ) (a : V n) :
    discrete_gaussian_lattice m Ω (affine_transform Ω a) = (ex (m ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals a.1 ⬝ᵥ affine_transform Ω a)))⁻¹ • ring_automorphism_lifting.K.one_point_coords m Ω a := by
  rw [h.gaussian_power_formula, smul_smul, inv_mul_cancel₀ (complex_exp_ne_zero_complex_exponential_fundamentals _), one_smul]

theorem polynomial_vanishing_characterization_vanishing_ideal_cone_geometry (h : symmetric_positive_definite_imaginary Ω) {m : ℕ} (hm : Even m) (m0 : m ≠ 0) (ι : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ)
    (ha : ∀ a : pair_of_rational_vectors n, ∃ (c : ℂ) (w : connected_decomposition_group_action n m → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic),
      discrete_gaussian_lattice m Ω (affine_transform Ω (replace_form a)) = c • fun i => ι (w i)) :
    ∃ S : Finset (MvPolynomial (Σ _ : Unit, connected_decomposition_group_action n m) integral_closure_of_integers_in_algebraic_closure), ∀ P : Unit → connected_decomposition_group_action n m → ℂ, (∀ j, P j ≠ 0) →
      (katznelson_vanishing_condition (ι.comp (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic)) S P ↔
        ∃ u ∈ Set.univ, ∀ j, ∃ c : ℂ, P j = c • discrete_gaussian_lattice m Ω u) := by
  obtain ⟨P, hP⟩ := h.lift_equiv_from_images
  obtain ⟨K, ceiling_quotient_formula, degree_formula_local_embedding_approximation⟩ := compact_fundamental_domain_vanishing_ideal_cone_geometry (n := n)
  have cone_eval_polynomial_analytic : ∀ m, AnalyticOnNhd ℂ (discrete_gaussian_lattice m Ω) Set.univ := fun m =>
    analytic_on_mth_order_derivative (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m
  have ne : ∀ m, Even m → m ≠ 0 → ∀ u, discrete_gaussian_lattice m Ω u ≠ 0 := fun m e e0 u => by
    obtain ⟨a, rfl⟩ := P.surjective u
    rw [hP, gaussian_moment_identity h]
    exact smul_ne_zero (inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals _)) (h.even_index_theta_nonzero e e0 a)
  have perm_cond_apply : ∀ m, Even m → ∀ x l, ∃ c : ℂ, discrete_gaussian_lattice m Ω (P (x + energy_vector l)) = c • discrete_gaussian_lattice m Ω (P x) :=
    fun m e x l => ⟨_, by rw [hP, gaussian_moment_identity h, h.gaussian_even_power_shift e, h.gaussian_power_formula, smul_smul, smul_smul]⟩
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ u ∈ Set.univ, ∃ x ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, discrete_gaussian_lattice m Ω u = c • discrete_gaussian_lattice m Ω x) ∧
        ∀ _ : Unit, ∃ c : ℂ, discrete_gaussian_lattice 2 Ω u = c • discrete_gaussian_lattice 2 Ω x :=
    ⟨P '' K, ceiling_quotient_formula.image P.continuous, Set.subset_univ _, fun u _ => by
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨x, hx, l, rfl⟩ := degree_formula_local_embedding_approximation a
      exact ⟨_, ⟨x, hx, rfl⟩, fun _ => perm_cond_apply m hm x l, fun _ => perm_cond_apply 2 even_two x l⟩⟩
  obtain ⟨S, hS⟩ := multi_cone_structure.finite_polynomial_characterization_with_compactness (K := Unit) (J := Unit) (g := fun _ => discrete_gaussian_lattice 2 Ω)
    (f := fun _ => discrete_gaussian_lattice m Ω) ⟨isOpen_univ, isPreconnected_univ, fun _ => cone_eval_polynomial_analytic 2,
      fun u _ _ => ne 2 even_two two_ne_zero u,
      cp.imp fun C k => ⟨k.1, k.2.1, fun u hu => (k.2.2 u hu).imp fun x hx => ⟨hx.1, hx.2.2⟩⟩,
      fun u _ t k => (k ()).elim fun c hc => h.level2_theta_derivative_injective hc⟩ (fun _ => cone_eval_polynomial_analytic m)
    (fun u _ _ => ne m hm m0 u) cp
  exact katznelson_vanishing_condition.morphism_extension_along_linear_map (fun _ => cone_eval_polynomial_analytic m) (fun u _ _ => ne m hm m0 u) hS ι
    (T := P '' (replace_form '' {b : pair_of_rational_vectors n | ∃ j, 2 ^ j • b ∈ integer_lattice_vanishing_ideal_cone_geometry n})) (Set.subset_univ _)
    (fun g hg z y _ => congrFun (Continuous.ext_on
      (P.surjective.denseRange.dense_image P.continuous (dense_torsion_image le_rfl))
      (continuousOn_univ.1 hg.continuousOn) continuous_const z) y) (by
      rintro _ ⟨_, ⟨a, -, rfl⟩, rfl⟩ _
      rw [hP]
      exact ha a)

theorem eval2_vanishing_equivalence_vanishing_ideal_cone_geometry {I : Type} (ι : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) (S : Finset (MvPolynomial (Σ _ : Unit, I) integral_closure_of_integers_in_algebraic_closure))
    (x : (Σ _ : Unit, I) → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic) : (∀ c : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ p ∈ S,
      eval₂ (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic) (fun i => c * x i) p = 0) ↔
      katznelson_vanishing_condition (ι.comp (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic)) S fun u i => ι (x ⟨u, i⟩) := by
  rw [katznelson_vanishing_condition.map ι (P := fun u i => x ⟨u, i⟩)]
  exact ⟨fun k c => k (c ()), fun k c => k fun _ => c⟩

theorem multiplicative_function_from_gaussian (h : symmetric_positive_definite_imaginary Ω) {r : ℕ} (hr : 2 ≤ r) (ι : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* ℂ) {θ : pair_of_rational_vectors n → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic} {c : ℂ}
    (hθ : ∀ a, gaussian_lattice_product Ω (replace_form a) = c * ι (θ a)) {k : Type} [NormedField k] (e : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic →+* k) :
    main_arithmetic_geometry_results r fun a => e (θ a) := by
  obtain ⟨j, hj⟩ := nonvanishing_gaussian_shift h hr
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * r ^ (j + 1) := ⟨_, rfl⟩
  have m0 : m ≠ 0 := hm ▸ mul_ne_zero two_ne_zero (pow_ne_zero _ (by omega))
  have membership_predicate_from_set_family : Even m := hm ▸ even_two_mul _
  have c0 : c ≠ 0 := by
    obtain ⟨b, -, hb⟩ := hj 0
    rw [zero_add, hθ] at hb
    exact left_ne_zero_of_mul hb
  have up : ∀ b : pair_of_rational_vectors n, r ^ (j + 1) • b ∈ integer_lattice_vanishing_ideal_cone_geometry n → m • b ∈ integer_lattice_vanishing_ideal_cone_geometry n := fun b hb => by
    rw [hm, mul_smul]; exact nsmul_mem hb _
  have weighted_finsupp_set : ∀ a : pair_of_rational_vectors n, ∃ (d : ℂ) (w : connected_decomposition_group_action n m → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic), d ≠ 0 ∧ (∀ i, ‖e (w i)‖ = 1) ∧
      discrete_gaussian_lattice m Ω (affine_transform Ω (replace_form a)) = d • fun i => ι (w i * θ (m • a + scaled_rational_vector_pair i)) := fun a => by
    choose w period_matrix_col0 between_points_inequality using fun i : connected_decomposition_group_action n m => root_of_unity_unit_norm_vanishing_ideal_cone_geometry ι e (alternating_dot_product (scaled_rational_vector_pair i) (m • a))
    refine ⟨_, w, mul_ne_zero (inv_ne_zero (complex_exp_ne_zero_complex_exponential_fundamentals
      (m ^ 2 * (embed_real_to_complex_complex_exponential_fundamentals (replace_form a).1 ⬝ᵥ affine_transform Ω (replace_form a))))) c0, between_points_inequality, ?_⟩
    rw [gaussian_moment_identity h, mul_smul]
    congr 1
    funext i
    simp only [ring_automorphism_lifting.K.one_point_coords, alg_ev_map, Pi.smul_apply, smul_eq_mul]
    rw [← norm_homogeneous_on_lattice, ← map_preserves_torsion_element, ← norm_additive_on_lattice, hθ, symmetric_form_preserved_under_map, map_mul, period_matrix_col0]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_ratCast]
    ring
  obtain ⟨S, hS⟩ := polynomial_vanishing_characterization_vanishing_ideal_cone_geometry h membership_predicate_from_set_family m0 ι fun a => by
    obtain ⟨d, w, -, -, k⟩ := weighted_finsupp_set a
    exact ⟨d, _, k⟩
  have substitution_preserves_property : ∀ x : (Σ _ : Unit, connected_decomposition_group_action n m) → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic, (∀ c : galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic, ∀ p ∈ S,
      eval₂ (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic) (fun i => c * x i) p = 0) ↔
      katznelson_vanishing_condition (ι.comp (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic)) S fun u i => ι (x ⟨u, i⟩) := eval2_vanishing_equivalence_vanishing_ideal_cone_geometry ι S
  have nz : ∀ x : (Σ _ : Unit, connected_decomposition_group_action n m) → galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic, x ≠ 0 →
      ∀ u : Unit, (fun i => ι (x ⟨u, i⟩)) ≠ 0 := fun x x0 u k =>
    x0 (funext fun i => (map_eq_zero ι).1 (congrFun k i.2))
  obtain ⟨C, hC⟩ := coordinate_norm_ratio_bound e (algebraMap integral_closure_of_integers_in_algebraic_closure galois_stabilizer_arithmetic.algebraic_closure_Q_galois_stabilizer_arithmetic) S (fun i => r ^ j • scaled_rational_vector_pair i.2 ∈ integer_lattice_vanishing_ideal_cone_geometry n)
    fun x hx left_kernel_of_one_minus_eps => by_contra fun x0 => by
      obtain ⟨u, -, k⟩ := (hS _ (nz x x0)).1 ((substitution_preserves_property x).1 hx)
      obtain ⟨d, hd⟩ := k ()
      obtain ⟨P, hP⟩ := h.lift_equiv_from_images
      obtain ⟨a, rfl⟩ := P.surjective u
      obtain ⟨b, exponential_size_bound, product_le_exponential⟩ := hj ((m : ℝ) • a)
      obtain ⟨i, l, rfl⟩ := decomposition_of_scalar_multiple m0 (up b (by rw [pow_succ', mul_smul]; exact nsmul_mem exponential_size_bound _))
      rw [norm_additive_on_lattice, map_pair_preserves_structure, map_preserves_torsion_element, ← add_assoc, gaussian_shift_formula_vanishing_ideal_cone_geometry h] at product_le_exponential
      rw [smul_add] at exponential_size_bound
      have ceiling_quotient_formula := congrFun hd i
      rw [left_kernel_of_one_minus_eps ⟨(), i⟩ ((add_mem_cancel_right (nsmul_mem (mem_lattice_iff_pair.2 ⟨l, rfl⟩) _)).1 exponential_size_bound), map_zero, hP,
        gaussian_moment_identity h] at ceiling_quotient_formula
      simp only [Pi.smul_apply, smul_eq_mul, ring_automorphism_lifting.K.one_point_coords, alg_ev_map, zero_eq_mul, mul_eq_zero, inv_eq_zero,
        complex_exp_ne_zero_complex_exponential_fundamentals, right_ne_zero_of_mul product_le_exponential, or_false] at ceiling_quotient_formula
      exact nz x x0 () (by rw [hd, ceiling_quotient_formula, zero_smul])
  refine ⟨j, C, fun a b hb => ?_⟩
  obtain ⟨i, l, rfl⟩ := decomposition_of_scalar_multiple m0 (up b hb)
  obtain ⟨d, w, d0, period_matrix_col0, k⟩ := weighted_finsupp_set ((m : ℚ)⁻¹ • a)
  rw [← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)] at k
  have x0 : (fun i : Σ _ : Unit, connected_decomposition_group_action n m => w i.2 * θ (a + scaled_rational_vector_pair i.2)) ≠ 0 := fun z => by
    have ceiling_quotient_formula := h.even_index_theta_nonzero membership_predicate_from_set_family m0 (replace_form ((m : ℚ)⁻¹ • a))
    rw [h.gaussian_power_formula, k] at ceiling_quotient_formula
    refine ceiling_quotient_formula (funext fun i => ?_)
    have : w i * θ (a + scaled_rational_vector_pair i) = 0 := congrFun z ⟨(), i⟩
    simp only [Pi.smul_apply, this, map_zero, smul_zero, Pi.zero_apply]
  have x1 := (hS _ (nz _ x0)).2 ⟨affine_transform Ω (replace_form ((m : ℚ)⁻¹ • a)), trivial, fun _ =>
    ⟨d⁻¹, by rw [k, inv_smul_smul₀ d0]⟩⟩
  obtain ⟨i', h1, h2, h3⟩ := hC (fun i : Σ _ : Unit, connected_decomposition_group_action n m => w i.2 * θ (a + scaled_rational_vector_pair i.2))
    ((substitution_preserves_property _).2 x1) x0 ⟨(), i⟩
  refine ⟨scaled_rational_vector_pair i'.2, h1, (map_ne_zero e).2 (right_ne_zero_of_mul h2), ?_⟩
  simp only [map_mul, norm_mul, period_matrix_col0, one_mul] at h3
  obtain ⟨v, v1, v2⟩ := root_of_unity_unit_norm_vanishing_ideal_cone_geometry ι e ((l.1 ⬝ᵥ l.2 : ℤ) - alternating_dot_product (pair_to_lattice_element l) (a + scaled_rational_vector_pair i))
  have : θ (a + (scaled_rational_vector_pair i + pair_to_lattice_element l)) = v * θ (a + scaled_rational_vector_pair i) := ι.injective (mul_left_cancel₀ c0 (by
    rw [← hθ, ← add_assoc, norm_additive_on_lattice, map_pair_preserves_structure, gaussian_shift_formula_vanishing_ideal_cone_geometry h, hθ, map_mul, v1, ← map_pair_preserves_structure, symmetric_form_preserved_under_map]
    push_cast
    ring))
  simpa only [this, map_mul, norm_mul, v2, one_mul] using h3

end vanishing_ideal_cone_geometry
