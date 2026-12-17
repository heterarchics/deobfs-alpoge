import Mathlib
import Proofs.transcendence_approximation
import Proofs.iterated_exponential_bounds

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main

namespace prime_ideal_variety_degree

open bounded_height_finiteness abc_analytic_foundation ideal_geometry_conjectures MvPolynomial

noncomputable section

attribute [local instance] Classical.propDecidable

theorem integral_dependence_via_adjoin {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) (F : MvPolynomial (Fin n) ℂ)
    (h : ∀ y ∈ abc_analytic_foundation.complex_affine_variety q, aeval y F = 0) : F ∈ q := by
  have : F ∈ vanishingIdeal ℂ (zeroLocus ℂ q) := h
  rwa [vanishingIdeal_zeroLocus_eq_radical, hq.radical] at this

theorem prime_ideal_nonempty_variety {n : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (hq : q.IsPrime) : ∃ y, y ∈ abc_analytic_foundation.complex_affine_variety q := by
  by_contra h
  push Not at h
  exact hq.ne_top ((Ideal.eq_top_iff_one q).2 (integral_dependence_via_adjoin hq 1 fun y hy => absurd hy (h y)))

def approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition (phi : pairwise_relation_polynomial) (N : ℕ) : MvPolynomial (Fin 2) ℚ := if h : 1 ≤ N then (phi N h).choose else 0

theorem main_degree_bound_and_vanishing (phi : pairwise_relation_polynomial) {N : ℕ} (h : 1 ≤ N) : (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi N).totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi N) = 0 ↔ j_related_by_hecke N x y := by
  unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition; rw [dif_pos h]; exact (phi N h).choose_spec

theorem degree_bound_only (phi : pairwise_relation_polynomial) (N : ℕ) : (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi N).totalDegree ≤ 2 * N ^ 4 := by
  by_cases h : 1 ≤ N
  · exact (main_degree_bound_and_vanishing phi h).1
  · unfold approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition; rw [dif_neg h]; simp

def iterated_twist {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) : MvPolynomial (Fin n) ℂ :=
  map (algebraMap ℚ ℂ) (rename ![i, k] P)

theorem eval_embed_two_var {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (y : Fin n → ℂ) :
    aeval y (iterated_twist i k P) = aeval ![y i, y k] P := by
  unfold iterated_twist
  rw [aeval_map_algebraMap, aeval_rename]
  have : y ∘ ![i, k] = ![y i, y k] := by
    funext j
    fin_cases j <;> rfl
  rw [this]

theorem embed_degree_bound {n : ℕ} (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) :
    (iterated_twist i k P).totalDegree ≤ P.totalDegree := by
  unfold iterated_twist
  refine le_trans (b := (rename ![i, k] P).totalDegree) ?_ (totalDegree_rename_le _ _)
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem embed_coeff_in_field {n : ℕ} (K : IntermediateField ℚ ℂ) (i k : Fin n) (P : MvPolynomial (Fin 2) ℚ) (m : Fin n →₀ ℕ) :
    (iterated_twist i k P).coeff m ∈ (K : Set ℂ) := by
  unfold iterated_twist
  rw [coeff_map]
  exact K.algebraMap_mem _

def gen {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ)) : MvPolynomial (Fin n) ℂ :=
  if h : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q' then h.choose
  else 0

theorem gen_properties_prime_ideal_variety_degree {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (h : gen K δ p q' ∉ q') : gen K δ p q' ∈ p ∧ (gen K δ p q').totalDegree ≤ δ ∧ ∀ m, (gen K δ p q').coeff m ∈ K := by
  unfold gen at h ⊢
  by_cases hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q'
  · rw [dif_pos hx]; exact hx.choose_spec.1
  · rw [dif_neg hx] at h; exact absurd q'.zero_mem h

theorem f_implies_property {n : ℕ} (K : Set ℂ) (δ : ℕ) (p q' : Ideal (MvPolynomial (Fin n) ℂ))
    (hx : ∃ F : MvPolynomial (Fin n) ℂ, (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ K) ∧ F ∉ q') :
    gen K δ p q' ∈ p ∧ gen K δ p q' ∉ q' := by
  unfold gen; rw [dif_pos hx]; exact ⟨hx.choose_spec.1.1, hx.choose_spec.2⟩

def param_growth (ν : ℕ → ℕ) (A D n e : ℕ) : ℕ := 4 * A * D * ν (e ^ ex n ^ (n + 1))
def param_power (ν : ℕ → ℕ) (A B D n e : ℕ) : ℕ := param_growth ν A D n e ^ (32 * entropy_bound_function B)

theorem complex_exp_ne_zero_torus_fourier_theta_series (n : ℕ) : ex n ^ (n + 1) ≠ 0 := by
  apply pow_ne_zero
  have : n + 8 ≤ ex n := by unfold ex; exact iterate_extensive 3 (n + 8)
  omega

theorem param_growth_monotone {ν : ℕ → ℕ} (hν : Monotone ν) (A D n : ℕ) : Monotone (param_growth ν A D n) := fun a b hab => by
  unfold param_growth; exact Nat.mul_le_mul_left _ (hν (Nat.pow_le_pow_left hab _))

theorem param_growth_lower_bound {ν : ℕ → ℕ} (hν : ∀ x, x ≤ ν x) {A D : ℕ} (hA : 1 ≤ A) (hD : 1 ≤ D) (n e : ℕ) :
    e ≤ param_growth ν A D n e := by
  unfold param_growth
  have h1 : e ≤ e ^ ex n ^ (n + 1) := Nat.le_self_pow (complex_exp_ne_zero_torus_fourier_theta_series n) e
  have h2 : 1 ≤ 4 * A * D := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ 4 by norm_num) hA) hD
    simpa using this
  calc e ≤ ν (e ^ ex n ^ (n + 1)) := h1.trans (hν _)
    _ = 1 * ν (e ^ ex n ^ (n + 1)) := (one_mul _).symm
    _ ≤ 4 * A * D * ν (e ^ ex n ^ (n + 1)) := Nat.mul_le_mul_right _ h2

theorem sq_le_pow_three (n : ℕ) : (n + 1) ^ 2 ≤ 2 ^ (n + 10) := by
  have key : ∀ n : ℕ, (n + 5) ^ 2 ≤ 2 ^ (n + 5) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [show n + 1 + 5 = (n + 5) + 1 by omega, pow_succ 2 (n + 5)]
      have h1 : (n + 5 + 1) ^ 2 ≤ 2 * (n + 5) ^ 2 := by ring_nf; nlinarith [sq_nonneg n]
      omega
  calc (n + 1) ^ 2 ≤ (n + 5) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ 2 ^ (n + 5) := key n
    _ ≤ 2 ^ (n + 10) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem iterate_lower_bound_prime_ideal_variety_degree {g : ℕ → ℕ} (hg : ∀ x, x ≤ g x) (δ : ℕ) : ∀ j, δ ≤ g^[j] δ
  | 0 => le_rfl
  | j + 1 => by rw [Function.iterate_succ_apply']; exact (iterate_lower_bound_prime_ideal_variety_degree hg δ j).trans (hg _)

theorem monotone_property_in_exponent {n : ℕ} {K : Set ℂ} {e e' : ℕ} {q : Ideal (MvPolynomial (Fin n) ℂ)} (h : sparse_generator_exists K e q)
    (he : e ≤ e') : sparse_generator_exists K e' q := by
  unfold sparse_generator_exists at h ⊢
  intro S hS
  obtain ⟨G, hG, h0, hd, boolean_component_weight, hc⟩ := h S hS
  exact ⟨G, hG, h0, hd.trans he, boolean_component_weight, hc⟩

theorem monotone_property_in_bound {X Y : ℝ} {x : ℂ} (h : bounded_quadratic_algebraic_number X x) (hXY : X ≤ Y) : bounded_quadratic_algebraic_number Y x := by
  unfold bounded_quadratic_algebraic_number at h ⊢
  obtain ⟨τ, a, b, c, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top⟩ := h
  exact ⟨τ, a, b, c, e1, e2, g_inverse_lipschitz, eventually_property_c_at_top.trans hXY⟩

end

end prime_ideal_variety_degree

open bounded_height_finiteness abc_analytic_foundation ideal_geometry_conjectures MvPolynomial prime_ideal_variety_degree

attribute [local instance] Classical.propDecidable in
theorem main_theorem_27 : finite_prime_chain_bound → is_special_vector_id → pairwise_relation_polynomial → coordinate_bound_for_prime_ideal → iterated_bound_implies_property := by
  intro tree one_le_I_one phi complex_linear_map_factorization A B ν n δ D K p hyp hFG h_field_condition h_factorization_9 h_k_g_snd
  have hA : 1 ≤ A := hyp.one
  have hD : 1 ≤ D := by
    obtain ⟨r, t, K₀, -, hfd, hfr, -⟩ := hFG
    have := Module.finrank_pos (R := abc_analytic_foundation.C.equivariance_data t) (M := K₀)
    omega
  have hk : 1 ≤ entropy_bound_function B := Nat.succ_le_of_lt (by unfold entropy_bound_function; positivity)
  have h_approx_bound_13 : ∀ e, e ≤ param_growth ν A D n e := param_growth_lower_bound hyp.le hA hD n
  have h_finite_dim_sub : Monotone (param_growth ν A D n) := param_growth_monotone hyp.mono A D n
  have hfm : Monotone (param_power ν A B D n) := fun a b hab => Nat.pow_le_pow_left (h_finite_dim_sub hab) _
  have hfl : ∀ x, x ≤ param_power ν A B D n x := fun x =>
    (h_approx_bound_13 x).trans (Nat.le_self_pow (by omega) _)
  have hg : (fun e => param_power ν A B D n e ^ 2 ^ (n + 5)) = compose_choice ν A B D n := by
    funext e
    show (param_growth ν A D n e ^ (32 * entropy_bound_function B)) ^ 2 ^ (n + 5) = param_growth ν A D n e ^ (entropy_bound_function B * 2 ^ (n + 10))
    have hex : 32 * entropy_bound_function B * 2 ^ (n + 5) = entropy_bound_function B * 2 ^ (n + 10) := by
      rw [pow_add 2 n 10, pow_add 2 n 5]; ring
    rw [← pow_mul, hex]
  have h_compose_le : ∀ x, x ≤ compose_choice ν A B D n x := fun x => by
    show x ≤ param_growth ν A D n x ^ (entropy_bound_function B * 2 ^ (n + 10))
    exact (h_approx_bound_13 x).trans (Nat.le_self_pow (Nat.mul_pos (by omega) (by positivity)).ne' _)
  have hsep : ∀ e q', δ ≤ e → q'.IsPrime → sparse_generator_exists (K : Set ℂ) e q' →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ param_power ν A B D n e ∧
        (∀ F ∈ Fs, is_pull_family (K : Set ℂ) (param_power ν A B D n e) Finset.univ F ∧ F ∉ q') ∧
          ∀ q ∈ {q | good_pair_relation codimension_irreducible_component_dimension_3 p q}, q' < q → ∃ F ∈ Fs, F ∈ q := by
    intro e q' he hq' total_coeff_degree
    have h_sum_ne_top : 2 ≤ param_growth ν A D n e := (h_factorization_9.trans he).trans (h_approx_bound_13 e)
    have hW : param_growth ν A D n e ≤ param_growth ν A D n e ^ (2 * entropy_bound_function B) := Nat.le_self_pow (by omega) _
    set V := param_growth ν A D n e with h_eval_3
    set W := V ^ (2 * entropy_bound_function B) with h_span
    have hX : full_theorem_hypotheses_bundle ν A B D n e = W := rfl
    have hfe : param_power ν A B D n e = V ^ (32 * entropy_bound_function B) := rfl
    have h_power_bound : W ^ 16 ≤ param_power ν A B D n e := by
      rw [hfe, h_span, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have distributivity_eq : 2 ≤ W := h_sum_ne_top.trans hW
    let T : Finset (MvPolynomial (Fin n) ℂ) :=
      (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).image
        (fun x : Fin n × Fin n × ℕ => iterated_twist x.1 x.2.1 (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi x.2.2))
    refine ⟨(insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q'), ?_, ?_, ?_⟩
    ·
      have hn : n ≤ W := h_field_condition.trans (he.trans ((h_approx_bound_13 e).trans hW))
      calc ((insert (gen (K : Set ℂ) δ p q') T).filter (· ∉ q')).card
          ≤ (insert (gen (K : Set ℂ) δ p q') T).card := Finset.card_filter_le _ _
        _ ≤ T.card + 1 := Finset.card_insert_le _ _
        _ ≤ n * (n * (W + 1)) + 1 := by
          have h : T.card ≤ (Finset.univ ×ˢ Finset.univ ×ˢ Finset.range (W + 1)).card := Finset.card_image_le
          simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, Finset.card_range] at h
          omega
        _ ≤ W * (W * (W + 1)) + 1 := by gcongr
        _ ≤ W ^ 16 := by
          have h3 : W * (W * (W + 1)) + 1 ≤ W ^ 4 := by
            have a1 : 2 * W ^ 3 ≤ W * W ^ 3 := Nat.mul_le_mul_right _ distributivity_eq
            have a2 : 2 * W ^ 2 ≤ W * W ^ 2 := Nat.mul_le_mul_right _ distributivity_eq
            have a3 : 2 * W ≤ W * W := Nat.mul_le_mul_right _ distributivity_eq
            have e1 : W * W ^ 3 = W ^ 4 := by ring
            have e2 : W * W ^ 2 = W ^ 3 := by ring
            have g_inverse_lipschitz : W * (W * (W + 1)) = W ^ 3 + W * W := by ring
            have eventually_property_c_at_top : W * W = W ^ 2 := by ring
            rw [g_inverse_lipschitz]; rw [e1] at a1; rw [e2] at a2; rw [eventually_property_c_at_top] at a3 ⊢
            omega
          exact h3.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
        _ ≤ param_power ν A B D n e := h_power_bound
    · intro F hF
      rw [Finset.mem_filter] at hF
      obtain ⟨hF, hnq⟩ := hF
      have kernel_nonzero : F ≠ 0 := fun h0 => hnq (h0 ▸ q'.zero_mem)
      rcases Finset.mem_insert.1 hF with rfl | hT
      · obtain ⟨-, hd, hc⟩ := gen_properties_prime_ideal_variety_degree (K : Set ℂ) δ p q' hnq
        refine ⟨⟨kernel_nonzero, hd.trans (he.trans (hfl e)), Finset.subset_univ _, hc⟩, hnq⟩
      · obtain ⟨⟨i, k', N⟩, hmem, rfl⟩ := Finset.mem_image.1 hT
        have hN : N ≤ W := by
          simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and] at hmem
          omega
        refine ⟨⟨kernel_nonzero, ?_, Finset.subset_univ _, embed_coeff_in_field K i k' _⟩, hnq⟩
        calc (iterated_twist i k' (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi N)).totalDegree ≤ 2 * N ^ 4 := (embed_degree_bound _ _ _).trans (degree_bound_only phi N)
          _ ≤ 2 * W ^ 4 := by gcongr
          _ ≤ W ^ 16 := by
            have h5 : 2 * W ^ 4 ≤ W ^ 5 := by
              rw [pow_succ, mul_comm 2]; exact Nat.mul_le_mul_left _ distributivity_eq
            exact h5.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
          _ ≤ param_power ν A B D n e := h_power_bound
    · intro q hq hlt
      have h_valuation_nonneg_2 : good_pair_relation codimension_irreducible_component_dimension_3 p q := hq
      unfold good_pair_relation at h_valuation_nonneg_2
      obtain ⟨hqp, hpq, h_alg_independent_2⟩ := h_valuation_nonneg_2
      by_cases hpq' : p ≤ q'
      · have hd := h_alg_independent_2 q' hq' hpq' hlt
        obtain ⟨i, k', N, hN, cubic_diophantine_bound_for_helper_fn, hnot⟩ :=
          one_le_I_one A B ν n e D K q' q hyp hFG (h_factorization_9.trans he) hq' hqp hlt.le total_coeff_degree hd
        have hN1 : 1 ≤ N := by
          by_contra h0
          obtain ⟨y, hy⟩ := prime_ideal_nonempty_variety hqp
          obtain ⟨τ, τ', h1, -, -⟩ := cubic_diophantine_bound_for_helper_fn y hy
          have h2 : (0 : ℝ) < (τ' : ℂ).im := τ'.2
          rw [h1, show N = 0 by omega] at h2
          simp at h2
        have hspec := (main_degree_bound_and_vanishing phi hN1).2
        refine ⟨iterated_twist i k' (approximation_by_integer_combinations_orthogonal_idempotent_eigen_decomposition phi N), ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, k', N), ?_, rfl⟩), ?_⟩
          · simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
            rw [← hX]; omega
          · intro hmem
            apply hnot
            intro y hy
            rw [← hspec, ← eval_embed_two_var]
            exact hy _ hmem
        · exact integral_dependence_via_adjoin hqp _ fun y hy => by rw [eval_embed_two_var, hspec]; exact cubic_diophantine_bound_for_helper_fn y hy
      · have hx : ∃ F : MvPolynomial (Fin n) ℂ,
            (F ∈ p ∧ F.totalDegree ≤ δ ∧ ∀ m, F.coeff m ∈ (K : Set ℂ)) ∧ F ∉ q' := by
          by_contra kernel_nonzero
          push Not at kernel_nonzero
          apply hpq'
          unfold bounded_degree_cut at h_k_g_snd
          rw [h_k_g_snd]
          exact (Ideal.radical_mono (Ideal.span_le.2 fun F hF => kernel_nonzero F hF)).trans hq'.radical.le
        obtain ⟨hg1, hg2⟩ := f_implies_property (K : Set ℂ) δ p q' hx
        exact ⟨gen (K : Set ℂ) δ p q', Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hg2⟩, hpq hg1⟩
  obtain ⟨hfin, hcard, total_coeff_degree⟩ := tree n δ K (param_power ν A B D n) {q | good_pair_relation codimension_irreducible_component_dimension_3 p q} h_field_condition h_factorization_9 hfm hfl
    (fun q hq => by have h_valuation_nonneg_2 : good_pair_relation codimension_irreducible_component_dimension_3 p q := hq; unfold good_pair_relation at h_valuation_nonneg_2; exact h_valuation_nonneg_2.1) hsep
  rw [hg] at hcard total_coeff_degree
  set u := (compose_choice ν A B D n)^[n + 1] δ with hu
  have h_degree_bound_34 : δ ≤ u := iterate_lower_bound_prime_ideal_variety_degree h_compose_le δ (n + 1)
  have hu1 : 1 ≤ u := by omega
  have hω : (compose_choice ν A B D n)^[n + 2] δ = compose_choice ν A B D n u := Function.iterate_succ_apply' _ _ _
  have deriv_u_eq_one : 1 ≤ param_growth ν A D n u := hu1.trans (h_approx_bound_13 u)
  have norm_sq_eq_4 : compose_choice ν A B D n u = param_growth ν A D n u ^ (entropy_bound_function B * 2 ^ (n + 10)) := rfl
  have hb1 : u ^ (n + 1) ^ 2 ≤ compose_choice ν A B D n u := by
    rw [norm_sq_eq_4]
    calc u ^ (n + 1) ^ 2 ≤ param_growth ν A D n u ^ (n + 1) ^ 2 := Nat.pow_le_pow_left (h_approx_bound_13 u) _
      _ ≤ param_growth ν A D n u ^ (entropy_bound_function B * 2 ^ (n + 10)) := Nat.pow_le_pow_right deriv_u_eq_one
          ((sq_le_pow_three n).trans (Nat.le_mul_of_pos_left _ (by omega)))
  have hb2 : (2 * A * D * u) ^ entropy_bound_function B ≤ compose_choice ν A B D n u := by
    rw [norm_sq_eq_4]
    have h1 : 2 * A * D * u ≤ param_growth ν A D n u := by
      unfold param_growth
      have hu' : u ≤ ν (u ^ ex n ^ (n + 1)) := (Nat.le_self_pow (complex_exp_ne_zero_torus_fourier_theta_series n) u).trans (hyp.le _)
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hu'
    calc (2 * A * D * u) ^ entropy_bound_function B ≤ param_growth ν A D n u ^ entropy_bound_function B := Nat.pow_le_pow_left h1 _
      _ ≤ param_growth ν A D n u ^ (entropy_bound_function B * 2 ^ (n + 10)) := Nat.pow_le_pow_right deriv_u_eq_one
          (Nat.le_mul_of_pos_right _ (by positivity))
  rw [hω]
  unfold bounded_separated_set_def
  refine ⟨hfin, hcard.trans hb1, fun q hq => ?_⟩
  have h_valuation_nonneg_2 : good_pair_relation codimension_irreducible_component_dimension_3 p q := hq
  have hqp : q.IsPrime := by unfold good_pair_relation at h_valuation_nonneg_2; exact h_valuation_nonneg_2.1
  have h_q_in_omega_set := total_coeff_degree q h_valuation_nonneg_2
  obtain ⟨preservation, infimum_related_value⟩ := complex_linear_map_factorization A B n u D K q hA hyp.abc hFG hu1 hqp h_q_in_omega_set
  exact ⟨monotone_property_in_exponent h_q_in_omega_set ((h_compose_le u)), fun i c hc hx => monotone_property_in_bound (preservation i c hc hx) (by exact_mod_cast hb2),
    fun i k N h1 h2 => (infimum_related_value i k N h1 h2).trans hb2⟩

end transcendence_approximation_main
