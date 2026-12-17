module
public import Proofs.height_lattice_reduction

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {F : Type} [Field F]

theorem fin_two_sup_equals_max (f : F → ℝ) (β : F) :
    ⨆ i : Fin (1 + 1), f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i) = max (f 1) (f β) := by
  have hb : BddAbove (Set.range fun i : Fin (1 + 1) => f ((Fin.cons 1 ![β] : Fin (1 + 1) → F) i)) :=
    (Set.finite_range _).bddAbove
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have hj : j = 0 := Subsingleton.elim _ _
      subst hj
      simp
  · refine max_le ?_ ?_
    · simpa using le_ciSup hb 0
    · simpa using le_ciSup hb 1

theorem pow_le_max_one_pow_mul {a : ℝ} (ha : 0 ≤ a) {m : ℕ} (hm : m ≠ 0) :
    a ^ m ≤ max 1 a ^ m * a := by
  rcases le_total a 1 with h | h
  · rw [max_eq_left h, one_pow, one_mul]
    exact pow_le_of_le_one ha h hm
  · rw [max_eq_right h]
    exact le_mul_of_one_le_right (pow_nonneg ha m) h

theorem number_field_embedding_lower_bound_instance : number_field_embedding_lower_bound_height_and_lattice_definitions := by
  classical
  intro F _ _ σ β hβ
  set x : Fin (1 + 1) → F := Fin.cons 1 ![β]
  set w₀ : InfinitePlace F := InfinitePlace.mk σ
  have ha : w₀ β = ‖σ β‖ := InfinitePlace.apply σ β
  have limit_of_frobenius_twists : ∀ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x = max 1 (w β) := fun w => by
    have h := fin_two_sup_equals_max (fun y => w y) β
    rw [show w 1 = 1 by simp] at h
    exact h
  have evaluate_at_onepoint : ∀ v : FinitePlace F, finite_place_sup_norm v x = max 1 (v β) := fun v => by
    have h := fin_two_sup_equals_max (fun y => v y) β
    rw [show v 1 = 1 by simp] at h
    exact h
  have hfin : ∏ᶠ v : FinitePlace F, v β ≤ ∏ᶠ v : FinitePlace F, finite_place_sup_norm v x := by
    simp_rw [evaluate_at_onepoint]
    refine finprod_le_finprod₀ (FinitePlace.hasFiniteMulSupport hβ) (fun v => by positivity) ?_
      (fun v => le_max_right _ _)
    refine Set.Finite.subset (FinitePlace.hasFiniteMulSupport hβ) fun v boolean_component_weight => ?_
    simp only [Function.mem_mulSupport] at boolean_component_weight ⊢
    intro h
    exact boolean_component_weight (by rw [h, max_self])
  have hinf : ∏ w : InfinitePlace F, w β ^ w.mult ≤
      (∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ‖σ β‖ := by
    simp_rw [limit_of_frobenius_twists]
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => w β ^ w.mult)
        (Finset.mem_univ w₀),
      ← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => max 1 (w β) ^ w.mult)
        (Finset.mem_univ w₀)]
    have h1 : w₀ β ^ w₀.mult ≤ max 1 (w₀ β) ^ w₀.mult * ‖σ β‖ := by
      rw [← ha]
      exact pow_le_max_one_pow_mul (by positivity) InfinitePlace.mult_ne_zero
    have h2 : ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult ≤
        ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
      Finset.prod_le_prod₀ (fun w _ => by positivity)
        (fun w _ => pow_le_pow_left₀ (by positivity) (le_max_right _ _) _)
    calc w₀ β ^ w₀.mult * ∏ w ∈ Finset.univ.erase w₀, w β ^ w.mult
        ≤ (max 1 (w₀ β) ^ w₀.mult * ‖σ β‖) * ∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult :=
          mul_le_mul h1 h2 (Finset.prod_nonneg fun w _ => by positivity) (by positivity)
      _ = max 1 (w₀ β) ^ w₀.mult * (∏ w ∈ Finset.univ.erase w₀, max 1 (w β) ^ w.mult) *
            ‖σ β‖ := by ring
  have key : 1 ≤ height_product_height_and_lattice_definitions x * ‖σ β‖ := by
    rw [← prod_abs_eq_one hβ]
    have hB : 0 ≤ ∏ᶠ v : FinitePlace F, v β := finprod_nonneg fun v => by positivity
    have hA' : 0 ≤ (∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ‖σ β‖ := by
      simp_rw [limit_of_frobenius_twists]; positivity
    calc (∏ w : InfinitePlace F, w β ^ w.mult) * ∏ᶠ v : FinitePlace F, v β
        ≤ ((∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult) * ‖σ β‖) * ∏ᶠ v : FinitePlace F, finite_place_sup_norm v x :=
          mul_le_mul hinf hfin hB hA'
      _ = height_product_height_and_lattice_definitions x * ‖σ β‖ := by rw [height_product_height_and_lattice_definitions]; ring
  have hR : 0 < height_product_height_and_lattice_definitions x := by
    by_contra h
    push_neg at h
    nlinarith [norm_nonneg (σ β)]
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hh : (Module.finrank ℚ F : ℝ) * height_with_unity_prepended ![β] = Real.log (height_product_height_and_lattice_definitions x) := by
    rw [height_with_unity_prepended, degree_weight_finsupp]
    field_simp
    rfl
  rw [hh, Real.exp_neg, Real.exp_log hR]
  exact (inv_le_iff_one_le_mul₀' hR).mpr key

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
