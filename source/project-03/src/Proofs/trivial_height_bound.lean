module
public import Proofs.mahler_measure_bound
public import Proofs.height_basic_inequalities

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

theorem trivial_prop_implies_height_exp_bound : height_exponential_bound_conjecture := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ height_product_height_and_lattice_definitions x := mahler_measure_ge_one x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended ![α]) = height_product_height_and_lattice_definitions x := by
    unfold height_with_unity_prepended degree_weight_finsupp
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := fun w => by
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finite_place_sup_norm v x := fun v => by
    unfold finite_place_sup_norm
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infinite_place_sup_norm_height_and_lattice_definitions w x := by
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have house_pow_le_pow_house : infinite_place_sup_norm_height_and_lattice_definitions w x ≤ infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have h_prod_bound_2 : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infinite_place_sup_norm_height_and_lattice_definitions w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have H_product_rule : infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans house_pow_le_pow_house)) h_prod_bound_2
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finite_place_sup_norm v x := one_le_finprod hF
  unfold height_product_height_and_lattice_definitions
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w' x ^ w'.mult := hw.trans (house_pow_le_pow_house.trans H_product_rule)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
