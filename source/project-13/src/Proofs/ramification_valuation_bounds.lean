import Proofs.etale_point_height_bound
import Proofs.poly_derivative_roots

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open Polynomial NumberField Module bounded_height_framework.One bounded_height_framework.algebraic_number_theory_minkowski
open diophantine_approximation_height_bounds (ht normalized_varying_places_height)

def is_upper_bound_valuation {A B : Type} [Field A] [NumberField A] [Field B] [NumberField B] (ι : A →+* B)
    (W : FinitePlace B)
    (w : FinitePlace A) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ z, W (ι z) = w z ^ m

def determinant_of_evaluated_embedding_matrix {k F L : Type} [Field k] [NumberField k] [Field F] [NumberField F] [Algebra k F]
    [Field L]
    [Algebra k L] {d s : ℕ} (x₀ : F) (ψ : Fin s → F →ₐ[k] L) (v : Matrix (Fin s) (Fin d) k) : L :=
  (Matrix.of fun b a => ψ a (ratio_mod_p x₀ (v b))).det

open Classical in
def local_height_contribution_field_jacobian_criterion_main_3 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) (e : FinitePlace F → ℤ)
    (P : FinitePlace F) : ℝ :=
  if P (d.factorial : F) = 1 then
    ((e P : ℝ) - 1 + if P x₀ = 1 ∧ P (1 - x₀) = 1 then 0 else 1) * Real.log
        (Ideal.absNorm P.maximalIdeal.asIdeal)
  else e P * Real.log (Ideal.absNorm P.maximalIdeal.asIdeal) + d * Real.log (4 * d * 4 ^ d) -
    d * Real.log (P (d.factorial : F))

def bounded_valuation_bound_property (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ) (x₀ : F)
    (lift_scale_factor : FinitePlace F → ℝ) : Prop :=
  ∀ (P : FinitePlace F) (w : FinitePlace k) (u : Fin d → k) (c : k) (e : ℕ), place_restricts_to_power P w →
    (∀ t : k, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (t • u) γ) → w c ≤
        Ideal.absNorm w.maximalIdeal.asIdeal →
    (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
        MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
      w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
        c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
    P (ratio_mod_p x₀ u) ≤ Real.exp (lift_scale_factor P) * min (P x₀) (P (1 - x₀))

def good_matrix_configuration (k : Type) {F ι : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d s e : ℕ)
    (x₀ : F) (v : Matrix (Fin s) (Fin d) k) (x : ι → k) (V : Matrix (Fin s) ι k) : Prop :=
  finrank k F = d ∧ x₀ ≠ 0 ∧ x₀ ≠ 1 ∧ LinearIndependent k v.row ∧
  (∀ c : Fin s → k, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (fun l => ∑ b, c b * v b l) γ) ∧
  ∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    ∃ l, x l = (d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ∧
      ∀ b, V b l / x l = partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) (v b) f

def place_extension_ramification : Prop := ∀ (A B : Type) [Field A] [NumberField A] [Field B] [NumberField B]
    (ι : A →+* B),
  (∀ W : FinitePlace B, ∃ w, is_upper_bound_valuation ι W w) ∧ (∀ W w w', is_upper_bound_valuation ι W w → is_upper_bound_valuation ι W w' → w = w') ∧
    ∀ w : FinitePlace A, ∃ π : A, order w π = 1

def finite_place_value_bounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F),
  (∀ z : F, z ≠ 0 → P z = (Ideal.absNorm P.maximalIdeal.asIdeal : ℝ) ^ (-order P z)) ∧
    ∀ y z : F, z ≠ 0 → P y < P z → P y * Ideal.absNorm P.maximalIdeal.asIdeal ≤ P z

def small_prime_at_place : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : FinitePlace F), ∃ q : ℕ,
    q.Prime ∧ P q < 1 ∧
  (∀ m : ℕ, ¬ q ∣ m → P m = 1) ∧ (q : ℝ) ≤ Ideal.absNorm P.maximalIdeal.asIdeal

def finite_place_log_product : Prop := ∀ (L : Type) [Field L] [NumberField L] (M : L), M ≠ 0 →
  ∑ W : InfinitePlace L, W.mult * Real.log (W M) + ∑ᶠ W : FinitePlace L, Real.log (W M) = 0

def place_sum_degree_formula : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
  (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (f : FinitePlace F → ℝ),
  (∀ v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below W = v) ∧ finrank ℚ F * ∑ W ∈ t, m W =
      finrank ℚ L) →
  (Function.support f).Finite →
    (finrank ℚ F : ℝ) * ∑ᶠ W, (m W : ℝ) * f (below W) = finrank ℚ L * ∑ᶠ v, f v

def main_valuation_inequality_field_jacobian_criterion_main : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (P : FinitePlace F) (w : FinitePlace k) (π : k) (u : Fin d → k) (c : k) (e : ℕ),
      finrank k F = d →
  x₀ ≠ 0 → x₀ ≠ 1 → place_restricts_to_power P w → order w π = 1 →
      (∀ t : k, ∃ γ, power_series_initial_conditions (charpoly_coeff_vector k d x₀) (t • u) γ) →
  w c ≤ Ideal.absNorm w.maximalIdeal.asIdeal →
  (∀ f ∈ reversed_hasse_list (MvPolynomial.X : Fin d → MvPolynomial (Fin d) ℚ),
      MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f ≠ 0 →
    w (partial_derivative_log_ratio (charpoly_coeff_vector k d x₀) u f -
      c * order w ((d.factorial : k) ^ e * MvPolynomial.aeval (charpoly_coeff_vector k d x₀) f)) ≤ 1) →
  P (ratio_mod_p x₀ u) * P (algebraMap k F π) ≤
      (4 * d * 4 ^ d * max 1 (P (d.factorial : F))⁻¹) ^ d * min (P x₀) (P (1 - x₀)) ∧
    ∀ q : ℕ, q.Prime → d < q → P q < 1 →
      P (ratio_mod_p x₀ u) * P (algebraMap k F π) ≤ min (P x₀) (P (1 - x₀)) ∧
        (P x₀ = 1 → P (ratio_mod_p x₀ u) * P (algebraMap k F π) < 1)

def place_order_realization_field_jacobian_criterion_main_3 (k : Type) {F : Type} [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
    (e : FinitePlace F → ℤ) : Prop :=
  ∀ P, ∃ (w : FinitePlace k) (π : k), place_restricts_to_power P w ∧ order w π = 1 ∧
      order P (algebraMap k F π) = e P

def finite_place_norm_bounds : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), place_order_realization_field_jacobian_criterion_main_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) ≠ 1), local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P ≤
        finrank ℚ F * (10 * (d + 1) ^ 3)

def height_sum_unit_places_bound : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ) (s : Finset (FinitePlace F)), x₀ ≠ 0 → x₀ ≠ 1 →
      place_order_realization_field_jacobian_criterion_main_3 k e →
    ∑ P ∈ s.filter (fun P => P (d.factorial : F) = 1), local_height_contribution_field_jacobian_criterion_main_3 d x₀ e P ≤
        finrank ℚ F * (normalized_varying_places_height x₀ + normalized_log_discriminant_algebraic_number_theory_minkowski F)

def height_support_finite : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F] (d : ℕ)
  (x₀ : F) (e : FinitePlace F → ℤ), x₀ ≠ 0 → x₀ ≠ 1 → place_order_realization_field_jacobian_criterion_main_3 k e →
    (Function.support (local_height_contribution_field_jacobian_criterion_main_3 d x₀ e)).Finite

def finite_place_exponential_bound : Prop := place_extension_ramification → finite_place_value_bounds → small_prime_at_place → main_valuation_inequality_field_jacobian_criterion_main → finite_place_norm_bounds → height_sum_unit_places_bound →
    height_support_finite →
  place_weighted_bound_field_jacobian_criterion_main

def nonarchimedean_det_bound_field_jacobian_criterion_main : Prop := ∀ (L : Type) [Field L] (v : AbsoluteValue L ℝ) (s : ℕ)
    (N : Matrix (Fin s) (Fin s) L)
  (b : Fin s → ℝ), IsNonarchimedean v → (∀ a a', v (N a a') ≤ b a') → v N.det ≤ ∏ a', b a'

def finite_place_height_bound_field_jacobian_criterion_main : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (lift_scale_factor : FinitePlace F → ℝ) (W : FinitePlace L)
  (w : FinitePlace k)
  (P : Fin s → FinitePlace F) (m : Fin s → ℕ) (C : Matrix (Fin s) (Fin s) k),
      good_matrix_configuration k d s e x₀ v x V →
  bounded_valuation_bound_property k d x₀ lift_scale_factor → is_upper_bound_valuation (algebraMap k L) W w → (∀ a z, W (ψ a z) = P a z ^ m a) →
  (∀ a, padic_valuation_condition w x ((C * V) a)) →
    W (determinant_of_evaluated_embedding_matrix x₀ ψ (C * v)) ≤ ∏ a, (Real.exp (lift_scale_factor (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a

def infinite_place_height_bound_field_jacobian_criterion_main : Prop := ∀ (k F L ι : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (d s e : ℕ) (x₀ : F) (v : Matrix (Fin s) (Fin d) k)
      (x : ι → k)
  (V : Matrix (Fin s) ι k) (ψ : Fin s → F →ₐ[k] L) (W : InfinitePlace L)
  (C : Matrix (Fin s) (Fin s) k),
  good_matrix_configuration k d s e x₀ v x V → (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
    W (determinant_of_evaluated_embedding_matrix x₀ ψ (C * v)) ≤
      s.factorial * (4 * d * 4 ^ d) ^ (d * s) * ∏ a, min (W (ψ a x₀)) (W (1 - ψ a x₀))

def auxiliary_height_inequality_field_jacobian_criterion_main : Prop := ∀ (k L σ ι : Type) [Field k] [NumberField k] [Field L] [NumberField L]
    [Algebra k L]
  [Fintype σ] [DecidableEq σ] (x : ι → k) (V : Matrix σ ι k) (M : L) (β : FinitePlace L → ℝ)
  (β' : InfinitePlace L → ℝ) (G : ℝ), M ≠ 0 → (Function.support β).Finite →
  (∀ C : Matrix σ σ k, C.det ≠ 0 →
    (∀ (w : FinitePlace k) (W : FinitePlace L), is_upper_bound_valuation (algebraMap k L) W w →
        (∀ a, padic_valuation_condition w x ((C * V) a)) →
      β W ≤ -Real.log (W (algebraMap k L C.det * M))) ∧
    ∀ W : InfinitePlace L, (∀ a l, W (algebraMap k L ((C * V) a l / x l)) ≤ 1) →
      β' W ≤ -Real.log (W (algebraMap k L C.det * M))) →
  finrank ℚ L * G ≤ ∑ᶠ W, β W + ∑ W, W.mult * β' W → auxiliary_bound_property_hensel_lift_transcendence x V G

def sum_height_bound_field_jacobian_criterion_main : Prop := ∀ (k F L : Type) [Field k] [NumberField k] [Field F] [NumberField F]
    [Algebra k F]
  [Field L] [NumberField L] [Algebra k L] (s : ℕ) (x₀ : F) (ψ : Fin s → F →ₐ[k] L)
      (lift_scale_factor : FinitePlace F → ℝ)
  (S : Finset (FinitePlace F)) (B : ℝ) (below : Fin s → FinitePlace L → FinitePlace F)
  (m : Fin s → FinitePlace L → ℕ),
  x₀ ≠ 0 → x₀ ≠ 1 → (∀ P ∉ S, lift_scale_factor P = 0) → ∑ P ∈ S, lift_scale_factor P ≤ B →
  (∀ a W, 0 < m a W ∧ ∀ z, W (ψ a z) = below a W z ^ m a W) →
  (∀ a v, ∃ t : Finset (FinitePlace L), (∀ W, W ∈ t ↔ below a W = v) ∧
    finrank ℚ F * ∑ W ∈ t, m a W = finrank ℚ L) →
  ∑ᶠ W, ∑ a, (m a W : ℝ) * (lift_scale_factor (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) ≤
    s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)

def log_factorial_growth_bounds : Prop := ∀ d s : ℕ, s ≤ d →
  s * (2 + 10 * ((d : ℝ) + 1) ^ 3 + d * Real.log (4 * d * 4 ^ d)) + Real.log s.factorial ≤
      degree_factorial_bound d

def padic_valuation_bounds : Prop := determinant_nonvanishing_extension → place_restriction_ramification → place_weighted_bound_field_jacobian_criterion_main → finite_place_height_bound_field_jacobian_criterion_main → infinite_place_height_bound_field_jacobian_criterion_main →
    auxiliary_height_inequality_field_jacobian_criterion_main →
  sum_height_bound_field_jacobian_criterion_main → log_factorial_growth_bounds → linear_independence_from_derivatives_field_jacobian_criterion_main

def subchain_one_dependencies : Prop := valuation_bound_on_hasse_quotient → finite_place_value_bounds → main_valuation_inequality_field_jacobian_criterion_main
def subchain_two_dependencies : Prop := ramification_log_bound → height_sum_unit_places_bound
def ramification_finiteness : Prop := ramification_log_bound → height_support_finite
def subchain_four_dependencies : Prop := nonarchimedean_det_bound_field_jacobian_criterion_main → place_extension_ramification → finite_place_height_bound_field_jacobian_criterion_main
def place_bound_linear_eval : Prop := valuation_bound_on_hasse_quotient → bounded_height_framework.diophantine_approximation_bounds.entropy_method_data.schanuel_height_assembly.perm_sign_norm → infinite_place_height_bound_field_jacobian_criterion_main
def subchain_six_dependencies : Prop := place_restriction_ramification → finite_place_log_product → place_sum_degree_formula → auxiliary_height_inequality_field_jacobian_criterion_main
def finite_support_log_min_2 : Prop := place_restriction_ramification → place_sum_degree_formula → sum_log_min_bound → sum_height_bound_field_jacobian_criterion_main

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module

theorem place_sum_scaling_identity : place_sum_degree_formula := by
  classical
  intro F L _ _ _ _ below m f last_component hf
  choose t ht hsum using last_component
  have hsupp : Function.support (fun W => (m W : ℝ) * f (below W)) ⊆ ↑(hf.toFinset.biUnion t) := by
    intro W hW
    have kernel_nonzero : f (below W) ≠ 0 := right_ne_zero_of_mul hW
    rw [Finset.coe_biUnion]
    exact Set.mem_biUnion (hf.mem_toFinset.2 kernel_nonzero) ((ht _ W).2 rfl)
  have hdisj : (↑hf.toFinset : Set (FinitePlace F)).PairwiseDisjoint t := by
    intro v _ v' _ hvv'
    rw [Function.onFun, Finset.disjoint_left]
    intro W h h'
    exact hvv' (((ht v W).1 h).symm.trans ((ht v' W).1 h'))
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    finsum_eq_sum_of_support_subset f (fun v boolean_component_weight => hf.mem_toFinset.2 boolean_component_weight),
    Finset.sum_biUnion hdisj, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hcast : (finrank ℚ F : ℝ) * ∑ W ∈ t v, (m W : ℝ) = finrank ℚ L := by
    exact_mod_cast hsum v
  rw [Finset.sum_congr rfl fun W hW => by rw [(ht v W).1 hW], ← Finset.sum_mul, ← mul_assoc, hcast]

end bounded_height_framework.field_jacobian_criterion_main

end

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField Module
open diophantine_approximation_height_bounds (ht)

namespace finite_support_log_min_2

theorem finite_support_log_min {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0)
    (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem finite_support_mul_composition {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (last_component : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v)
    (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := last_component v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end finite_support_log_min_2

open finite_support_log_min_2 in
theorem ramification_aware_height_bound_field_jacobian_criterion_main_3 : finite_support_log_min_2 := by
  intro h_prime_ideal hCS h_join_defect k F L _ _ _ _ _ _ _ _ s x₀ ψ lift_scale_factor S B below m h0 h1 hS hB _ last_component
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => lift_scale_factor P + Real.log (min (P x₀) (P (1 - x₀))) with def_g_def
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with h_witt_eq
  have h_sq_bound_2 : (Function.support lift_scale_factor).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have h_support_finite_3 : (Function.support g).Finite :=
    (h_sq_bound_2.union (finite_support_log_min h0 h1)).subset (Function.support_add _ _)
  have finsum_eq_finsupp_sum : ∑ᶠ P, lift_scale_factor P = ∑ P ∈ S, lift_scale_factor P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have finitary_sum_bound : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [def_g_def, finsum_add_distrib h_sq_bound_2 (finite_support_log_min h0 h1), finsum_eq_finsupp_sum]
    linarith
  have hcusp := h_join_defect F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (last_component a) h_support_finite_3
    have hinf := (h_prime_ideal F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => finite_support_mul_composition (below a) (m a) g
      (fun v => (last_component a v).imp fun t ht => ht.1) h_support_finite_3
  have h_sum_log_min_eq : ∑ W : InfinitePlace L, W.mult * ∑ a,
      Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [h_witt_eq, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (lift_scale_factor (below a W) + Real.log
      (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L,
            W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, h_sum_log_min_eq, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) :=
          Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end bounded_height_framework.field_jacobian_criterion_main

end

namespace bounded_height_framework.field_jacobian_criterion_main

theorem prove_nonarchimedean_det_bound : nonarchimedean_det_bound_field_jacobian_criterion_main := by
  intro L _ v s N b boolean_component_weight hN
  classical
  rw [Matrix.det_apply']
  obtain ⟨σ, -, hσ⟩ := boolean_component_weight.finset_image_add_of_nonempty
    (fun σ : Equiv.Perm (Fin s) => ((Equiv.Perm.sign σ : ℤ) : L) * ∏ i, N (σ i) i)
        Finset.univ_nonempty
  refine hσ.trans ?_
  have bounded_dep_constant : v ((Equiv.Perm.sign σ : ℤ) : L) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [map_mul, bounded_dep_constant, one_mul, map_prod]
  gcongr with i
  exact hN _ _

end bounded_height_framework.field_jacobian_criterion_main

noncomputable section
namespace bounded_height_framework.field_jacobian_criterion_main
open NumberField

namespace finite_place_log_product

theorem log_prod_finite_places {L : Type} [Field L] [NumberField L] {M : L} (hM : M ≠ 0) :
    Real.log (∏ᶠ W : FinitePlace L, W M) = ∑ᶠ W : FinitePlace L, Real.log (W M) := by
  have hfin : (Function.mulSupport fun W : FinitePlace L => W M).Finite :=
    FinitePlace.hasFiniteMulSupport hM
  have hsub : (Function.support fun W : FinitePlace L => Real.log (W M)) ⊆ hfin.toFinset := by
    intro W hW
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro h1
    exact hW (by simp [h1])
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ hsub,
    Real.log_prod]
  intro W _
  exact (map_ne_zero W).mpr hM

end finite_place_log_product

theorem alias_of_log_prod_finite_places : finite_place_log_product := by
  intro L _ _ M hM
  have h := NumberField.prod_abs_eq_one hM
  have hinf : ∀ W : InfinitePlace L, W M ^ W.mult ≠ 0 := fun W =>
    pow_ne_zero _ (by simpa using hM)
  have hfin : (∏ᶠ W : FinitePlace L, W M) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have nonvanishing_log_representation := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun W _ => hinf W) hfin,
    Real.log_prod (fun W _ => hinf W), finite_place_log_product.log_prod_finite_places hM] at nonvanishing_log_representation
  simpa [Real.log_pow] using nonvanishing_log_representation

end bounded_height_framework.field_jacobian_criterion_main

end
