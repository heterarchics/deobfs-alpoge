import Proofs.weil_height_norm_bounds
import Proofs.house_bound_infinite_places
import Proofs.minkowski_discriminant_bound
import Proofs.valuation_height_bounds_2
import Proofs.index_type_convenience
import Proofs.bounded_height_base
import Proofs.bounded_height_framework
import Proofs.height_data_and_rules
import Proofs.zmod_lattice_rank
import Proofs.expression_tree_distance_bounds
import Proofs.frobenius_lift_filtration
import Proofs.homogeneous_polynomial_existence
import Proofs.prime_factorization_bounds
import Proofs.abc_height_conjecture
import Proofs.abc_conjecture_formulation
import Mathlib.Algebra.AffineMonoid.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace multivariate_polynomial_homogeneous.weil_height_bounds_2

open NumberField Module

variable {F : Type} [Field F] [NumberField F]

private theorem house_int_mul_pow_bound (m : ℤ) (y : F) (k : ℕ) :
    house ((m : F) * y ^ k) ≤ |(m : ℝ)| * max 1 (house y) ^ k := by
  refine (house_mul_le _ _).trans ?_
  rw [house_intCast, Int.cast_abs, house_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (house_nonneg y) (le_max_right _ _) k)
    (abs_nonneg _)

private theorem ideal_absnorm_house_bound (c : 𝓞 F) :
    ((Ideal.absNorm (Ideal.span {c}) : ℕ) : ℝ) ≤ max 1 (house (c : F)) ^ finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs,
    ← power_basis_discriminant.product_of_galois_embeddings_equals_norm,
    ← power_basis_discriminant.card_algebra_maps_eq_finite_rank, ← Finset.card_univ, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ =>
    (norm_embedding_le_house _ σ.toRingHom).trans (le_max_right _ _)

private theorem discr_multiple_decomposition (θ : 𝓞 F) (pb : PowerBasis ℚ F) (hpb : pb.gen = θ)
    (n : ℤ) (hn : (n : ℚ) = Algebra.discr ℚ pb.basis) (x : 𝓞 F) (ν : ℤ) (hν : 0 < ν) :
    ∃ s w : 𝓞 F, (n : 𝓞 F) * x = s + (ν : 𝓞 F) * w ∧
      house (s : F) ≤ finrank ℚ F * ((ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F) := by
  have hθ : IsIntegral ℤ (θ : F) := θ.isIntegral_coe
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin ℚ (B := pb) (hpb ▸ hθ) x.isIntegral_coe
  rw [hpb, Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h_nat_degree_bound : (minpoly ℤ (θ : F)).Monic := minpoly.monic hθ
  set q := p %ₘ minpoly ℤ (θ : F)
  have total_coeff_degree : q.natDegree < finrank ℚ F := by
    refine (Polynomial.natDegree_modByMonic_lt p h_nat_degree_bound (minpoly.ne_one ℤ _)).trans_le ?_
    rw [← h_nat_degree_bound.natDegree_map (algebraMap ℤ ℚ),
      ← minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hθ]
    exact minpoly.natDegree_le _
  have hq : Polynomial.aeval θ q = (n : 𝓞 F) * x := by
    apply RingOfIntegers.ext
    have h : ((Polynomial.aeval θ q : 𝓞 F) : F) = Polynomial.aeval (θ : F) q :=
      (Polynomial.aeval_algebraMap_apply F θ q).symm
    have hp' : Polynomial.aeval (θ : F) p = Algebra.discr ℚ pb.basis • (x : F) := hp
    rw [h, Polynomial.aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp', ← hn]
    simp [Algebra.smul_def]
  refine ⟨∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i % ν : ℤ) : 𝓞 F) * θ ^ i,
    ∑ i ∈ Finset.range (finrank ℚ F), ((q.coeff i / ν : ℤ) : 𝓞 F) * θ ^ i, ?_, ?_⟩
  · rw [← hq, Polynomial.aeval_eq_sum_range' total_coeff_degree, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← Int.mul_ediv_add_emod (q.coeff i) ν]
    ring
  · push_cast
    refine (house_sum_le_sum_house _ _).trans ?_
    calc _ ≤ ∑ _i ∈ Finset.range (finrank ℚ F), (ν : ℝ) * max 1 (house (θ : F)) ^ finrank ℚ F :=
          Finset.sum_le_sum fun i hi => (house_int_mul_pow_bound _ _ _).trans <| by
            have h0 : 0 ≤ q.coeff i % ν := Int.emod_nonneg _ hν.ne'
            gcongr
            · rw [abs_of_nonneg (by exact_mod_cast h0)]
              exact_mod_cast (Int.emod_lt_of_pos _ hν).le
            · exact le_max_left _ _
            · exact (Finset.mem_range.1 hi).le
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem log_max_one_sqrt_discr_bound {x : ℝ}
    (hx : x ≤ Real.sqrt |(discr F : ℝ)| * 2 ^ finrank ℚ F + 2) :
    Real.log (max 1 x) ≤ (finrank ℚ F + 3) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hsq : 1 ≤ Real.sqrt |(discr F : ℝ)| := Real.one_le_sqrt.2 hD
  have h2 : (1 : ℝ) ≤ 2 ^ finrank ℚ F := one_le_pow₀ one_le_two
  have hle : max 1 x ≤ 2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)| := by
    rw [pow_add]
    exact max_le (by nlinarith) (by nlinarith)
  have nonvanishing_log_representation : Real.log (2 ^ (finrank ℚ F + 2) * Real.sqrt |(discr F : ℝ)|) =
      (finrank ℚ F + 2) * Real.log 2 + Real.log |(discr F : ℝ)| / 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_sqrt (abs_nonneg _)]
    push_cast
    ring
  have h := (Real.log_le_log (by positivity) hle).trans_eq nonvanishing_log_representation
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h_log_nonneg_12 : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg hD
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
  nlinarith [mul_le_mul_of_nonneg_left h_log_two_nonneg (by positivity : (0 : ℝ) ≤ finrank ℚ F + 2),
    mul_nonneg hd h_log_nonneg_12]

theorem two_generator_ideal_integer_bound {F : Type} [Field F] [NumberField F] (a c : 𝓞 F) (hc : c ≠ 0) :
    ∃ (s t : 𝓞 F) (M₀ : ℤ), M₀ ≠ 0 ∧ s * a + t * c = M₀ ∧
      Real.log |(M₀ : ℝ)| ≤ Real.log (Ideal.absNorm (Ideal.span {a, c}) : ℝ) +
        cubic_bound_constant (finrank ℚ F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F ∧
      bounded_height_framework.height_bound_monomial_system.log_house s ≤ finrank ℚ F * bounded_height_framework.height_bound_monomial_system.log_house c + cubic_bound_constant (finrank ℚ F) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
  obtain ⟨θ, hθ, integral_generator⟩ := power_basis_discriminant.exists_generator_with_bounded_house F
  obtain ⟨pb, hpb⟩ := power_basis_discriminant.generator_gives_power_basis (θ : F) hθ
  obtain ⟨n, hn⟩ := power_basis_discriminant.power_basis_discriminant_is_integer pb (hpb ▸ θ.isIntegral_coe)
  set d := finrank ℚ F
  set H := max 1 (house (θ : F))
  have one_le_h : 1 ≤ H := le_max_left _ _
  have hnle : |(n : ℝ)| ≤ (2 * H) ^ (2 * (d * d)) := by
    simpa [← pb.finrank] using
      power_basis_discriminant.discriminant_bound_by_house pb n hn H one_le_h (hpb ▸ le_max_right _ _)
  have quadratic_form_real_part_nonnegativity : n ≠ 0 := by
    rintro rfl
    exact Algebra.discr_not_zero_of_basis ℚ pb.basis (by rw [← hn, Int.cast_zero])
  have valuation_bound_submodule_2 : Ideal.absNorm (Ideal.span {a, c}) ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact fun h => hc (by simpa [h] using (Ideal.subset_span (by simp) : c ∈ Ideal.span {a, c}))
  have h_nonneg_4 : Ideal.absNorm (Ideal.span {c}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨s₀, t₀, hst⟩ := Ideal.mem_span_pair.1 (Ideal.absNorm_mem (Ideal.span {a, c}))
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {c}))
  obtain ⟨s, w, theta_series_eq, hs⟩ := discr_multiple_decomposition θ pb hpb n hn s₀
    (Ideal.absNorm (Ideal.span {c}) : ℤ) (by exact_mod_cast Nat.pos_of_ne_zero h_nonneg_4)
  push_cast at theta_series_eq hs
  have log_bound_3 : Real.log H ≤ (d + 3) * bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := log_max_one_sqrt_discr_bound integral_generator
  have complexification_tensor_lift : 1 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F := by
    unfold bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system
    linarith [Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F) :
      (1 : ℝ) ≤ |(discr F : ℝ)|)]
  have moller_character_formula : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have moller_column_decomposition : (1 : ℝ) ≤ d := by exact_mod_cast Module.finrank_pos
  have h_log_two_nonneg : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hB : (cubic_bound_constant d : ℝ) = 100 * ((d : ℝ) + 1) ^ 3 := by
    simp [cubic_bound_constant]
  refine ⟨s, n * t₀ + g * w * a, n * Ideal.absNorm (Ideal.span {a, c}), ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero quadratic_form_real_part_nonnegativity (by exact_mod_cast valuation_bound_submodule_2)
  · push_cast
    linear_combination (n : 𝓞 F) * hst - a * theta_series_eq + w * a * hg
  · have hnpos : 0 < |(n : ℝ)| := abs_pos.2 (by exact_mod_cast quadratic_form_real_part_nonnegativity)
    have log_le_log_height : Real.log |(n : ℝ)| ≤ 2 * (d * d) * (Real.log 2 + Real.log H) := by
      have := Real.log_le_log hnpos hnle
      rwa [Real.log_pow, Real.log_mul two_ne_zero (by positivity), Nat.cast_mul, Nat.cast_mul,
        Nat.cast_ofNat] at this
    have hA : (0 : ℝ) ≤ 2 * (d * d) := by positivity
    have coefficients_realizable_as_mvpolynomials : 2 * ((d : ℝ) * d) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg moller_character_formula moller_character_formula) moller_character_formula, mul_nonneg moller_character_formula moller_character_formula]
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, Real.log_mul hnpos.ne' (by positivity),
      Nat.abs_cast, hB]
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add h_log_two_nonneg log_bound_3) hA,
      mul_le_mul_of_nonneg_left complexification_tensor_lift hA, mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials
          (by linarith : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)]
  · have h_one_le_nu : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span {c}) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h_nonneg_4
    have hX1 : 1 ≤ (d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d) :=
      one_le_mul_of_one_le_of_one_le moller_column_decomposition (one_le_mul_of_one_le_of_one_le h_one_le_nu (one_le_pow₀ one_le_h))
    have h_log_abs_norm_le : Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) ≤ d * bounded_height_framework.height_bound_monomial_system.log_house c := by
      rw [bounded_height_framework.height_bound_monomial_system.log_house, ← Real.log_pow]
      exact Real.log_le_log (by linarith) (ideal_absnorm_house_bound c)
    have log_le_id_2 := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < d)
    have coefficients_realizable_as_mvpolynomials : (d : ℝ) * (d + 4) ≤ 100 * ((d : ℝ) + 1) ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg moller_character_formula moller_character_formula) moller_character_formula, mul_nonneg moller_character_formula moller_character_formula]
    rw [bounded_height_framework.height_bound_monomial_system.log_house, hB]
    calc Real.log (max 1 (house (s : F)))
        ≤ Real.log ((d : ℝ) * ((Ideal.absNorm (Ideal.span {c}) : ℝ) * H ^ d)) :=
          Real.log_le_log (by positivity) (max_le hX1 hs)
      _ = Real.log d + Real.log (Ideal.absNorm (Ideal.span {c}) : ℝ) + d * Real.log H := by
          rw [Real.log_mul (by positivity) (by positivity),
            Real.log_mul (by positivity) (by positivity), Real.log_pow]
          ring
      _ ≤ _ := by
          nlinarith [mul_le_mul_of_nonneg_left log_bound_3 moller_character_formula, mul_le_mul_of_nonneg_left complexification_tensor_lift moller_character_formula,
            mul_le_mul_of_nonneg_right coefficients_realizable_as_mvpolynomials (by linarith : 0 ≤ bounded_height_framework.height_bound_monomial_system.discr_log_bound_height_bound_monomial_system F)]

end multivariate_polynomial_homogeneous.weil_height_bounds_2
