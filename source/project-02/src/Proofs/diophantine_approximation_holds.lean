import Proofs.filtration_pair_well_defined
import Proofs.irreducibility_criterion
import Proofs.uniform_height_bound_6
import Proofs.geometric_height_conjecture

namespace bounded_height_framework.smooth_proper_integral_curve
open Module NumberField Height

theorem uniform_bound_from_eventual {g n : ℕ} (h : ∀ s, g + n ≤ s → ∃ B, height_inequality_property_field_extension_valuation g n s (1 / (s + 1)) B) (d : ℕ) (ε : ℝ)
    (hε : ε > 0) : ∃ B, height_inequality_property_field_extension_valuation g n d ε B := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨B, hB⟩ := h (k + g + n + d) (by omega)
  refine ⟨B, fun F E _ _ _ _ _ P σ S deg gen good m hm t s a s' a' h₁ h₂ h₃ h₄ =>
    (hB F E P σ S (by omega) gen good m hm t s a s' a' h₁ h₂ h₃ h₄).trans
      (mul_le_mul_of_nonneg_left (bound_by_exponential S ?_ le_rfl) (by positivity))⟩
  refine add_le_add_right (le_trans ?_ hk.le) _
  gcongr
  omega

theorem height_one_spectrum_bound_property.irreducible {A : ℕ → ℕ} (h : height_one_spectrum_bound_property A) {g : ℕ} (two : 2 ≤ g) : genus_g_irreducible_polynomial_existence g := fun d => by
  refine ⟨8 * g - 8, d * ∑ e ∈ Finset.range (d + 1), (A (g + e) : ℝ), fun F _ _ C S deg gen good => ?_⟩
  obtain ⟨z, G, top, irreducible_of_monic_mod_maximal, zero, le, small⟩ := gen ▸ h F C S (gen ▸ two) good
  refine ⟨z, G, ⟨top, irreducible_of_monic_mod_maximal.ne_zero, zero, le⟩, irreducible_of_monic_mod_maximal, le_trans ?_ (bound_by_exponential S (a := finrank ℚ F * A (g + finrank ℚ F))
    (B := finrank ℚ F * A (g + finrank ℚ F)) ?_ ?_)⟩
  · have one : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast finrank_pos
    have : 0 ≤ ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    simp only [diophantine_approximation_height_bounds.ht, ← Finset.sum_div, linear_recurrence_and_polynomial_bounds.conductor_bound] at small
    rw [div_le_iff₀ (by positivity)] at small
    refine small.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (div_le_self this one)) le_rfl) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans_eq ?_)
    unfold bound
    ring
  all_goals
    gcongr
    exact Finset.single_le_sum (f := fun e => (A (g + e) : ℝ)) (fun _ _ => by positivity) (by simp; omega)

theorem linear_bound_adjustment {x e a b y : ℝ} (he : 0 < e) (hb : 0 ≤ b) (hy : 1 ≤ y) (h : x / e ≤ a * y + b) :
    x ≤ e * (a + b) * y := by
  rw [div_le_iff₀ he] at h
  nlinarith [mul_nonneg he.le (mul_nonneg hb (sub_nonneg.2 hy))]

theorem baker_bunyakin_height_bound (p : irreducibility_criterion_prop) {a b : ℕ → ℕ → ℝ} (pos : ∀ n e, 0 ≤ a n e ∧ 0 ≤ b n e) (h : ∀ (d δ : ℕ) (K : Type)
    [Field K] [NumberField K] (i : K →+* height_bound_transcendence.algebraic_closure_Q_galois_stabilizer_arithmetic) (G : MvPolynomial (Fin 2) K) (H : ℝ), finrank ℚ K = d →
    G.totalDegree ≤ δ → height_bound_transcendence.good_polynomial_height_bound_transcendence (G.map i) → (∀ m, diophantine_approximation_height_bounds.ht (G.coeff m) ≤ H) → ∀ P : Fin 2 → K,
    MvPolynomial.eval P G = 0 → ∀ j, diophantine_approximation_height_bounds.ht (P j) ≤ a δ d * (1 + H + Real.log |(discr K : ℝ)|) + b δ d) :
    log_height_bound_for_roots_field_extension_valuation := fun d n => by
  refine ⟨∑ e ∈ Finset.range (d + 1), e * (a n e + b n e), fun E _ _ i G C z P deg two half_module irreducible_of_monic_mod_maximal tr zero j => ?_⟩
  have one : (1 : ℝ) ≤ finrank ℚ E := by exact_mod_cast finrank_pos
  have D : 0 ≤ Real.log |(discr E : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have H : 0 ≤ sum_log_height_coefficients G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have e : ![z 0, z 1] = z := by ext k; fin_cases k <;> rfl
  have top := half_module.1
  rw [← e, Matrix.range_cons_cons_empty] at top
  have le : G.totalDegree ≤ n := by
    simpa only [MvPolynomial.totalDegree, MvPolynomial.support_map_of_injective _ i.injective] using half_module.2.2.2
  have := h _ n E i G (sum_log_height_coefficients G) rfl le ((p _).2 ⟨irreducible_of_monic_mod_maximal, C, _, _, tr, top, e.symm ▸ half_module.2.2.1, two⟩)
    (fun m => (div_le_self (zero_le_logHeight₁ _) one).trans (by
      by_cases hm : m ∈ G.support
      · exact Finset.single_le_sum (f := fun m => logHeight₁ (G.coeff m)) (fun _ _ => zero_le_logHeight₁ _) hm
      · simpa [MvPolynomial.notMem_support_iff.1 hm] using H)) P zero j
  refine (linear_bound_adjustment (by positivity) (pos _ _).2 (by linarith) this).trans (mul_le_mul ?_ (by linarith)
    (by linarith) (Finset.sum_nonneg fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)))
  exact Finset.single_le_sum (f := fun k : ℕ => k * (a n k + b n k))
    (fun k _ => mul_nonneg k.cast_nonneg (add_nonneg (pos n k).1 (pos n k).2)) (by simp; omega)

theorem diophantine_approximation_main_field_extension_valuation (w : main_reduction_theorem_field_extension_valuation) (weighted_tree_extension : genus_g_bound_extension) (lines : genus_two_equivalence) (genus_one_bounded : genus_one_boundedness_implies_property)
    (uniform_height_bound_for_genus_at_least_two : genus_ge_two_main_implication_2) (h : measure_minkowski_constructions) {A : ℕ → ℕ} (s : height_one_spectrum_bound_property A) (p : irreducibility_criterion_prop) (g n : ℕ)
    (derive_from_bundle_fock_space_operator_algebra_3 : 2 < 2 * g + n) : height_bound_conjecture_field_extension_valuation g n := by
  have le (s : ℕ) : (1 + 1 / (s + 1) : ℝ) ≤ 1 + 1 :=
    add_le_add_right (div_le_one_of_le₀ (by simp) (by positivity)) _
  obtain rfl | pos := g.eq_zero_or_pos
  · obtain ⟨a, b⟩ := lines n (by omega)
    exact w 0 n (uniform_bound_from_eventual fun s hs => ⟨_, a s _ _ ((h s).1 n (by omega))⟩) (b fun d =>
      ⟨_, fun F E _ _ _ _ _ P u f α S deg a b c => ((h (n + d)).1 n (by omega) F E P u f α S (by omega) a b c).trans
        (bound_by_exponential S ((le _).trans_eq one_add_one_eq_two) le_rfl)⟩)
  refine w g n (uniform_bound_from_eventual fun s hs => ⟨_, weighted_tree_extension g n s _ _ pos (((h s).2 g pos).2 n hs).1⟩) ?_
  obtain rfl | two : g = 1 ∨ 2 ≤ g := by omega
  · refine genus_one_bounded n fun d => ⟨height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 23 (1 + n + d), fun F _ _ P j I S deg a b c e f => ?_⟩
    obtain ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      (((h (1 + n + d)).2 1 pos).2 n (by omega)).1 F P j I S (by omega) a b c e f
    exact ⟨E, _, _, _, χ, μ, ν, h₁, h₂, h₃, h₄, h₅,
      h₆.trans (mul_le_mul_of_nonneg_left (bound_by_exponential S (le _) le_rfl) (Nat.cast_nonneg _))⟩
  · exact uniform_height_bound_for_genus_at_least_two g n two (s.irreducible two) (baker_bunyakin_height_bound p (fun _ _ => ⟨by positivity, by positivity⟩)
      counting_degree_bounds.half_module)

def diophantine_approximation_property_field_extension_valuation : Prop := ∀ s n : ℕ,
  (2 ≤ n → n ≤ s → height_inequality_property_field_extension_valuation 0 n s (1 / (s + 1)) (height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 24 s + 4 * s)) ∧
    ∀ g, 0 < g → g + n ≤ s → height_inequality_property_field_extension_valuation g n s (1 / (s + 1)) (height_bound_conjectures_2.iterated_ackermann_composite_height_bound_conjectures_3 23 s + 4 * s)

theorem diophantine_approximation_holds (weighted_tree_extension : genus_g_bound_extension) (lines : genus_two_equivalence) (h : measure_minkowski_constructions) : diophantine_approximation_property_field_extension_valuation := fun s n =>
  ⟨fun two le => (lines n two).1 s _ _ ((h s).1 n le), fun g pos le => weighted_tree_extension g n s _ _ pos (((h s).2 g pos).2 n le).1⟩

end bounded_height_framework.smooth_proper_integral_curve
