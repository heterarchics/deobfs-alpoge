module
public import Proofs.bounded_poly_height_estimates
import Proofs.valuation_height_properties

@[expose] public section

noncomputable section
namespace valuation_height_bounds_3.heights_valuations_kahler.height_bound_estimates
open NumberField Module Polynomial IntermediateField bounded_height_framework.V bounded_height_framework.V.algebraic_independence_bounding diophantine_approximation_height_bounds valuation_height_bounds_3.matrix_filtration_data

section good_hypothesis
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure algebraic_structure_data_height_bound_estimates (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  delta_eq_adjoin_root_quadratic_presentation_3 : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  q_ne_zero_embedding_weighted_sum_approximation : Q ≠ 0
  minimal_poly_degree_equals_height : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  poly_bounded_height_3 : ∀ l l' a, poly_bounded_degree_height n (c * A) (T l l' a)
  poly_bounded_height_2 : poly_bounded_degree_height n (c * A) Q
  poly_bounded_height : ∀ i a, poly_bounded_degree_height n (c * A) (e i a)

def algebraic_structure_data_height_bound_estimates.v {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def valuation_bound_main_statement_holds (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem poly_bounded_degree_height.height_bound_monotonicity_height_bound_estimates {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : poly_bounded_degree_height d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : poly_bounded_degree_height d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem poly_bounded_degree_height.height_bound_product_height_bound_estimates {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : poly_bounded_degree_height (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : poly_bounded_degree_height (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    poly_bounded_degree_height ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (height_bound_product_polynomials hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_height_ineq_3 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem poly_bounded_degree_height.height_bound_sum_height_bound_estimates {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, poly_bounded_degree_height d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    poly_bounded_degree_height d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (height_bound_sum_polynomials s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_height_ineq_3 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem poly_bounded_degree_height.height_bound_derivative_height_bound_estimates_2 {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : poly_bounded_degree_height (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    poly_bounded_degree_height (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (height_bound_derivative_height_bound_estimates_3 hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_height_ineq_3 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem poly_bounded_degree_height.height_bound_difference_height_bound_estimates {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : poly_bounded_degree_height d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : poly_bounded_degree_height d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    poly_bounded_degree_height d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (height_bound_difference_polynomials hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_height_ineq_3 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem poly_bounded_degree_height.height_bound_exponent_adjustment {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : poly_bounded_degree_height d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (val_transform_under_rational_map : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : poly_bounded_degree_height d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel val_transform_under_rational_map] at h2
  exact_mod_cast h2

theorem poly_bounded_degree_height.height_bound_scalar_mult {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : poly_bounded_degree_height d h p) : poly_bounded_degree_height d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using height_bound_negation_height_bound_estimates hp

theorem element_in_bounded_poly_span.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : element_in_bounded_poly_span F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    element_in_bounded_poly_span F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def algebraic_structure_data_height_bound_estimates.apply_single_index {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem algebraic_structure_data_height_bound_estimates.single_index_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.apply_single_index i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.minimal_poly_degree_equals_height i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.apply_single_index i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [algebraic_structure_data_height_bound_estimates.apply_single_index, map_sum, map_mul, Finset.sum_mul]

def algebraic_structure_data_height_bound_estimates.hensel_derivative_val_one_factorization {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.apply_single_index i a₁ a

theorem algebraic_structure_data_height_bound_estimates.family_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.hensel_derivative_val_one_factorization P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.apply_single_index i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.single_index_eval_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [algebraic_structure_data_height_bound_estimates.hensel_derivative_val_one_factorization, map_sum, map_mul, Finset.sum_mul]

def algebraic_structure_data_height_bound_estimates.lie_adjugation_intertwining {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.hensel_derivative_val_one_factorization (𝓒.hensel_derivative_val_one_factorization (𝓒.apply_single_index i.1 l) i.2.1) i.2.2

theorem algebraic_structure_data_height_bound_estimates.triple_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * triple_product_heights_valuations_kahler 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.lie_adjugation_intertwining i l a) * 𝓒.b a := by
  rw [algebraic_structure_data_height_bound_estimates.lie_adjugation_intertwining, ← 𝓒.family_eval_eq, ← 𝓒.family_eval_eq, ← 𝓒.single_index_eval_eq]
  simp only [triple_product_heights_valuations_kahler, map_mul]; ring

def algebraic_structure_data_height_bound_estimates.wronskian_style_poly {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem algebraic_structure_data_height_bound_estimates.derivative_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.wronskian_style_poly P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.delta_eq_adjoin_root_quadratic_presentation_3, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.minimal_poly_degree_equals_height (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.wronskian_style_poly P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [algebraic_structure_data_height_bound_estimates.wronskian_style_poly, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def algebraic_structure_data_height_bound_estimates.bilinear_product_poly {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem algebraic_structure_data_height_bound_estimates.bilinear_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.bilinear_product_poly P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [algebraic_structure_data_height_bound_estimates.bilinear_product_poly, map_sum, map_mul, Finset.sum_mul]

def algebraic_structure_data_height_bound_estimates.antisymmetric_product_poly {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.bilinear_product_poly P (𝓒.wronskian_style_poly P') a - 𝓒.bilinear_product_poly P' (𝓒.wronskian_style_poly P) a

theorem algebraic_structure_data_height_bound_estimates.antisymmetric_eval_eq {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.antisymmetric_product_poly P P' a) * 𝓒.b a := by
  have e1 := 𝓒.bilinear_eval_eq P (𝓒.wronskian_style_poly P')
  have e2 := 𝓒.bilinear_eval_eq P' (𝓒.wronskian_style_poly P)
  rw [← hσ, ← 𝓒.derivative_eval_eq σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.derivative_eval_eq σ P hσ] at e2
  simp only [algebraic_structure_data_height_bound_estimates.antisymmetric_product_poly, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem poly_bounded_degree_height.height_trivial_scaling {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : poly_bounded_degree_height n (c * A) p) : poly_bounded_degree_height (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem algebraic_structure_data_height_bound_estimates.height_single_index_bound {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    poly_bounded_degree_height (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.apply_single_index i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := poly_bounded_degree_height.height_bound_sum_height_bound_estimates (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => poly_bounded_degree_height.height_bound_product_height_bound_estimates hA (by omega) hβ ((𝓒.poly_bounded_height i a').height_trivial_scaling hA (by omega))
      ((𝓒.poly_bounded_height_3 l a' a).height_trivial_scaling hA (by omega)))
  exact h.height_bound_monotonicity_height_bound_estimates hA (by omega) (by norm_num) (by norm_num) hβ

theorem algebraic_structure_data_height_bound_estimates.height_family_index_bound {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, poly_bounded_degree_height (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    poly_bounded_degree_height ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.hensel_derivative_val_one_factorization P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact poly_bounded_degree_height.height_bound_sum_height_bound_estimates (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => poly_bounded_degree_height.height_bound_product_height_bound_estimates hA (by omega) hβ (hP a₁)
      ((𝓒.height_single_index_bound hA i a₁ a).height_bound_monotonicity_height_bound_estimates hA le_rfl le_rfl hk hβ))

theorem algebraic_structure_data_height_bound_estimates.height_wronskian_bound {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, poly_bounded_degree_height n (c * A) (P a)) (a : Fin M) :
    poly_bounded_degree_height (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.wronskian_style_poly P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).height_trivial_scaling hA hc
  have product_manifold_block_decomposition := 𝓒.poly_bounded_height_2.height_trivial_scaling hA hc
  have matrix_auxiliary_linear_relation_existence := product_manifold_block_decomposition.height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have lie_adjoint_and_bilinear_forms := (hP1 a).height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have coefficientwise_derivation_on_polynomial := ((hP1 a).height_bound_derivative_height_bound_estimates_2 hA hn hβ).height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 2) (le_refl 2) hβ
  have weighted_sum_with_log_term := (product_manifold_block_decomposition.height_bound_derivative_height_bound_estimates_2 hA hn hβ).height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ matrix_auxiliary_linear_relation_existence coefficientwise_derivation_on_polynomial).height_bound_monotonicity_height_bound_estimates hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have double_poly_map := (poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ weighted_sum_with_log_term lie_adjoint_and_bilinear_forms).height_bound_monotonicity_height_bound_estimates hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := poly_bounded_degree_height.height_bound_scalar_mult 𝓒.ε_eq (poly_bounded_degree_height.height_bound_difference_height_bound_estimates hA hβ m1 double_poly_map)
  have A2 := (poly_bounded_degree_height.height_bound_sum_height_bound_estimates (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ (hP1 l)
      ((𝓒.poly_bounded_height (some l) a).height_trivial_scaling hA hc))).height_bound_monotonicity_height_bound_estimates hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := poly_bounded_degree_height.height_bound_difference_height_bound_estimates hA hβ A1 (height_bound_negation_height_bound_estimates A2)
  simp only [algebraic_structure_data_height_bound_estimates.wronskian_style_poly]
  rw [← sub_neg_eq_add]
  exact h.height_bound_monotonicity_height_bound_estimates hA le_rfl (by norm_num) le_rfl hβ

theorem algebraic_structure_data_height_bound_estimates.pairwise_polynomial_degree_bound {M n c : ℕ} {A : ℝ} (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, poly_bounded_degree_height n (c * A) (P a))
    (hP' : ∀ a, poly_bounded_degree_height n (c * A) (P' a)) (a : Fin M) :
    poly_bounded_degree_height (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.antisymmetric_product_poly P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, poly_bounded_degree_height n (c * A) (R a)) →
      (∀ a, poly_bounded_degree_height n (c * A) (R' a)) →
      poly_bounded_degree_height (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.bilinear_product_poly R (𝓒.wronskian_style_poly R') a) := by
    intro R R' hR hR'
    have h := poly_bounded_degree_height.height_bound_sum_height_bound_estimates (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => poly_bounded_degree_height.height_bound_sum_height_bound_estimates (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ
          ((poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ
            (((hR l).height_trivial_scaling hA hc).height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.height_wronskian_bound hA hR' l')).height_bound_monotonicity_height_bound_estimates hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.poly_bounded_height_3 l l' a).height_trivial_scaling hA hc).height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.height_bound_monotonicity_height_bound_estimates hA (by omega) (by norm_num) (by norm_num) hβ
  exact (poly_bounded_degree_height.height_bound_difference_height_bound_estimates hA hβ (hmul hP hP') (hmul hP' hP)).height_bound_monotonicity_height_bound_estimates hA le_rfl (by norm_num)
    le_rfl hβ

theorem power_times_linear_monotone_bound {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem cubic_polynomial_growth_bounds {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_c_le_beta : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have apply_bound_lemma : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left h_c_le_beta 17)
  have morphism_evaluation_at_points : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) apply_bound_lemma
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem sextic_polynomial_growth_bounds {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_c_le_beta : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_pow_le_2 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left h_c_le_beta 15)
  have morphism_evaluation_at_points : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) h_pow_le_2
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem algebraic_structure_data_height_bound_estimates.single_element_degree_bound (hS : linear_system_height_bound) {M n c : ℕ} {A : ℝ}
    (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (fintype_inst : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (fintype_inst a) * 𝓒.b a)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ a, poly_bounded_degree_height n (c * A) (fintype_inst a)) (hex : ∃ n' h', element_in_bounded_poly_span F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    element_in_bounded_poly_span F 𝓒.x 𝓒.b (valuation_bound_main_statement_holds M n c)
      ((((valuation_bound_main_statement_holds M n c + 2) ^ (valuation_bound_main_statement_holds M n c + 2) : ℕ) : ℝ) *
        (1 + valuation_bound_main_statement_holds M n c * A)) 𝓒.v σ := by
  have h_c_le_beta : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := bounded_finite_set_spanning hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.q_ne_zero_embedding_weighted_sum_approximation 𝓒.apply_single_index fintype_inst (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.poly_bounded_height_2.height_trivial_scaling hA hc).height_bound_exponent_adjustment hA (by omega) (by norm_num) (by norm_num) h_c_le_beta)
    (fun i l a => (𝓒.height_single_index_bound hA i l a).height_bound_exponent_adjustment hA le_rfl (by norm_num) (by norm_num) h_c_le_beta)
    (fun a => ((log_height_upper_bound_height_bounds_and_monotonicity a).height_trivial_scaling hA hc).height_bound_exponent_adjustment hA (by omega) (by norm_num) (by norm_num) h_c_le_beta)
    𝓒.single_index_eval_eq hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, reduction_coordinate_height_dichotomy⟩ := cubic_polynomial_growth_bounds (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    h_c_le_beta
  refine hgl.mono hd (power_times_linear_monotone_bound hA ?_ reduction_coordinate_height_dichotomy)
  simpa only [Fintype.card_option, Fintype.card_fin, valuation_bound_main_statement_holds] using hs

theorem algebraic_structure_data_height_bound_estimates.commutator_degree_bound (hS : linear_system_height_bound) {M n c : ℕ} {A : ℝ}
    (𝓒 : algebraic_structure_data_height_bound_estimates F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (fintype_inst poly_seq_sigma : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (fintype_inst a) * 𝓒.b a)
    (aeval_sum_eq : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (poly_seq_sigma a) * 𝓒.b a)
    (log_height_upper_bound_height_bounds_and_monotonicity : ∀ a, poly_bounded_degree_height n (c * A) (fintype_inst a)) (hsz' : ∀ a, poly_bounded_degree_height n (c * A) (poly_seq_sigma a))
    (hex : ∃ n' h', element_in_bounded_poly_span F 𝓒.x 𝓒.b n' h' (triple_product_heights_valuations_kahler 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    element_in_bounded_poly_span F 𝓒.x 𝓒.b (valuation_bound_main_statement_holds M n c)
      ((((valuation_bound_main_statement_holds M n c + 2) ^ (valuation_bound_main_statement_holds M n c + 2) : ℕ) : ℝ) *
        (1 + valuation_bound_main_statement_holds M n c * A)) (triple_product_heights_valuations_kahler 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have h_c_le_beta : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have q_bracket_bound := 𝓒.poly_bounded_height_2.height_trivial_scaling hA hc
  have pm_identity := (poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ q_bracket_bound q_bracket_bound).height_bound_monotonicity_height_bound_estimates hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have ev_negation_identity := poly_bounded_degree_height.height_bound_product_height_bound_estimates hA hn hβ pm_identity
    (q_bracket_bound.height_bound_monotonicity_height_bound_estimates hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have lie_adj_intertwining : ∀ i l a, poly_bounded_degree_height (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.lie_adjugation_intertwining i l a) := by
    intro i l a
    have s2 := 𝓒.height_family_index_bound hA (le_refl 3) (fun a => 𝓒.height_single_index_bound hA i.1 l a) i.2.1
    have main_theorem_chain_2_main_implication_chains := 𝓒.height_family_index_bound hA (by norm_num) s2 i.2.2 a
    exact main_theorem_chain_2_main_implication_chains.height_bound_exponent_adjustment hA (by omega) (by norm_num) (by norm_num) h_c_le_beta
  have hgl := bounded_finite_set_spanning hS 𝓒.x 𝓒.b 𝓒.indep hM (triple_product_heights_valuations_kahler 𝓒.v) (none, none, none)
    (by simp [triple_product_heights_valuations_kahler, algebraic_structure_data_height_bound_estimates.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.q_ne_zero_embedding_weighted_sum_approximation 𝓒.q_ne_zero_embedding_weighted_sum_approximation) 𝓒.q_ne_zero_embedding_weighted_sum_approximation) 𝓒.lie_adjugation_intertwining (𝓒.antisymmetric_product_poly fintype_inst poly_seq_sigma) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (ev_negation_identity.height_bound_exponent_adjustment hA (by omega) (by norm_num) (by norm_num) h_c_le_beta) lie_adj_intertwining
    (fun a => (𝓒.pairwise_polynomial_degree_bound hA log_height_upper_bound_height_bounds_and_monotonicity hsz' a).height_bound_exponent_adjustment hA (by omega) (by norm_num)
      (by norm_num) h_c_le_beta)
    𝓒.triple_eval_eq (𝓒.antisymmetric_eval_eq σ σ' fintype_inst poly_seq_sigma hfσ aeval_sum_eq) ⟨C', hfC⟩
  obtain ⟨hd, hs, h_pow_le_2⟩ := sextic_polynomial_growth_bounds (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) h_c_le_beta
  refine hgl.mono hd (power_times_linear_monotone_bound hA ?_ h_pow_le_2)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, valuation_bound_main_statement_holds] using hs

end good_hypothesis

end valuation_height_bounds_3.heights_valuations_kahler.height_bound_estimates
