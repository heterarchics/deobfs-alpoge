import Proofs.sum_sq_norms_properties

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
open main_multivariable_approximation (complex_vector_main_multivariable_approximation squared_norm_sum_main_multivariable_approximation)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : structure_with_polynomial_data X n} {f g : X → ℂ}

theorem analytic_on_subset_covering_map_analytic_foundations {O O' : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ) (h_comap_bound : IsOpen O') (hs : O' ⊆ O) :
    U.local_section O' σ := ⟨h_comap_bound, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem analytic_on_tendsto {O : Set (complex_vector_main_multivariable_approximation n)} {σ : complex_vector_main_multivariable_approximation n → X} (h : U.local_section O σ) {ξ : complex_vector_main_multivariable_approximation n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem analytic_on_congr (hf : U.holomorphic_on_chart f) (h : EqOn f g U.Ω) : U.holomorphic_on_chart g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem analytic_on_const (c : ℂ) : U.holomorphic_on_chart fun _ => c := fun _ _ _ => differentiableOn_const c

theorem holomorphic_add (hf : U.holomorphic_on_chart f) (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem analytic_on_sub (hf : U.holomorphic_on_chart f) (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem analytic_on_mul (hf : U.holomorphic_on_chart f) (hg : U.holomorphic_on_chart g) : U.holomorphic_on_chart fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem holomorphic_pow (hf : U.holomorphic_on_chart f) (k : ℕ) : U.holomorphic_on_chart fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem analytic_on_inv (hf : U.holomorphic_on_chart f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.holomorphic_on_chart fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem analytic_on_finprod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.holomorphic_on_chart (F i)) :
    U.holomorphic_on_chart fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using analytic_on_const 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      analytic_on_mul (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem analytic_on_composition {S : Set (complex_vector_main_multivariable_approximation n)} {u : complex_vector_main_multivariable_approximation n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.holomorphic_on_chart fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem analytic_on_mvpolynomial_eval (Q : MvPolynomial (Fin n) ℂ) : U.holomorphic_on_chart fun x => MvPolynomial.eval (U.p x) Q :=
  analytic_on_composition (multivariate_polynomial_differentiable Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem analytic_on_growth_lemma {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := polynomial_eval_growth_bound_discriminant_height_main U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := one_le_one_plus_norm_bound (U.p x)
  have h0 := one_plus_sum_sq_norms_pos (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ e := by gcongr

theorem analytic_on_of_growth_bound (hf : U.holomorphic_on_chart f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ m) : U.polynomial_growth_holomorphic f := by
  obtain ⟨C', -, h'⟩ := analytic_on_growth_lemma h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem analytic_on_growth_bound_eventually (hf : U.polynomial_growth_holomorphic f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact analytic_on_growth_lemma h k (by nlinarith [Nat.zero_le k])

theorem analytic_on_uniform_growth_bound {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.polynomial_growth_holomorphic (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + squared_norm_sum_main_multivariable_approximation (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => analytic_on_growth_bound_eventually (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := one_plus_sum_sq_norms_pos (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem regular_function_eq_on (hf : U.polynomial_growth_holomorphic f) (h : EqOn f g U.Ω) : U.polynomial_growth_holomorphic g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨analytic_on_congr hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem mvpoly_eval_preserves_differentiability (Q : MvPolynomial (Fin n) ℂ) : U.polynomial_growth_holomorphic fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := polynomial_eval_growth_bound_discriminant_height_main Q
  exact analytic_on_of_growth_bound (analytic_on_mvpolynomial_eval Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem regular_constant_function (c : ℂ) : U.polynomial_growth_holomorphic fun _ => c :=
  analytic_on_of_growth_bound (analytic_on_const c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem regular_add (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((analytic_on_growth_bound_eventually hf).and (analytic_on_growth_bound_eventually hg)).exists
  refine ⟨holomorphic_add hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem bounded_product_v2 (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨analytic_on_mul hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem regular_sub (hf : U.polynomial_growth_holomorphic f) (hg : U.polynomial_growth_holomorphic g) : U.polynomial_growth_holomorphic fun x => f x - g x :=
  regular_function_eq_on (regular_add hf (bounded_product_v2 (regular_constant_function (-1)) hg)) fun x _ => by ring

theorem regular_pow (hf : U.polynomial_growth_holomorphic f) (k : ℕ) : U.polynomial_growth_holomorphic fun x => f x ^ k := by
  induction k with
  | zero => simpa using regular_constant_function 1
  | succ k ih => simpa [pow_succ] using bounded_product_v2 ih hf

theorem regular_finset_sum {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.polynomial_growth_holomorphic (F i)) :
    U.polynomial_growth_holomorphic fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using regular_constant_function 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      regular_add (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem regular_finset_prod {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.polynomial_growth_holomorphic (F i)) :
    U.polynomial_growth_holomorphic fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using regular_constant_function 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      bounded_product_v2 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem regular_inverse_nonvanishing (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.polynomial_growth_holomorphic fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  analytic_on_of_growth_bound (analytic_on_inv (analytic_on_mvpolynomial_eval U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end bounded_height_framework.height_bound_conjectures_2.submodule_generation_predicate
