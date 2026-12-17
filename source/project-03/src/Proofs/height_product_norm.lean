module
public import Proofs.siegel_lemma_height_bounds
public import Proofs.place_product_height

@[expose] public section

noncomputable section
namespace bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
open NumberField

variable {F : Type} [Field F] [NumberField F]

theorem exp_finrank_product_identity {n : ℕ} (α : Fin n → F) :
    Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) = height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hR : 0 < height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) := zero_lt_one.trans_le (house_cons_one_ge_one α)
  have hh : (Module.finrank ℚ F : ℝ) * height_with_unity_prepended α = Real.log (height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F)) := by
    rw [height_with_unity_prepended, degree_weight_finsupp]
    field_simp
  rw [hh, Real.exp_log hR]

theorem ring_hom_image_bounded_by_mahler_measure (σ : F →+* ℝ) {n : ℕ} (α : Fin n → F) (i : Fin n) :
    |σ (α i)| ≤ height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) := by
  classical
  set x : Fin (n + 1) → F := Fin.cons 1 α with hx
  set w₀ : InfinitePlace F := InfinitePlace.mk (Complex.ofRealHom.comp σ)
  have ha : w₀ (α i) = |σ (α i)| := by
    rw [InfinitePlace.apply]
    simp
  have h1 : w₀ (α i) ≤ infinite_place_sup_norm_height_and_lattice_definitions w₀ x := by
    unfold infinite_place_sup_norm_height_and_lattice_definitions
    exact le_ciSup_of_le (Set.finite_range fun k => w₀ (x k)).bddAbove i.succ
      (by rw [hx, Fin.cons_succ])
  have h2 : infinite_place_sup_norm_height_and_lattice_definitions w₀ x ≤ infinite_place_sup_norm_height_and_lattice_definitions w₀ x ^ w₀.mult :=
    le_self_pow₀ (infinite_place_max_ge_one w₀ α) InfinitePlace.mult_ne_zero
  have h3 : infinite_place_sup_norm_height_and_lattice_definitions w₀ x ^ w₀.mult ≤ ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult := by
    rw [← Finset.mul_prod_erase Finset.univ (fun w : InfinitePlace F => infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult)
      (Finset.mem_univ w₀)]
    exact le_mul_of_one_le_right (pow_nonneg (zero_le_one.trans (infinite_place_max_ge_one w₀ α)) _)
      (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (infinite_place_max_ge_one w α))
  have h4 : ∏ w : InfinitePlace F, infinite_place_sup_norm_height_and_lattice_definitions w x ^ w.mult ≤ height_product_height_and_lattice_definitions x := by
    unfold height_product_height_and_lattice_definitions
    exact le_mul_of_one_le_right
      (Finset.prod_nonneg fun w _ => pow_nonneg (zero_le_one.trans (infinite_place_max_ge_one w α)) _)
      (one_le_finprod fun v => finite_place_max_ge_one v α)
  rw [← ha]
  exact h1.trans (h2.trans (h3.trans h4))

theorem round_abs_bound (r : ℝ) : |(round r : ℝ)| ≤ |r| + 1 / 2 := by
  have h1 := abs_sub_abs_le_abs_sub (round r : ℝ) r
  have h2 := abs_sub_round r
  rw [abs_sub_comm] at h1
  linarith

theorem norm_bound_via_exponential : norm_bound_exp := by
  intro F _ _ n α σ q hq
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) = height_product_height_and_lattice_definitions (Fin.cons 1 α : Fin (n + 1) → F) :=
    exp_finrank_product_identity α
  have fourier_parity : 1 ≤ Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) := by
    rw [hE]; exact house_cons_one_ge_one α
  have integral_valued_implies_bounded_denominator : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs hq
  unfold sup_norm_integer_vector
  refine ciSup_le fun k => ?_
  refine Fin.cases ?_ (fun i => ?_) k
  · simp only [round_scaled_embeddings, Fin.cons_zero]
    nlinarith
  · simp only [round_scaled_embeddings, Fin.cons_succ]
    have h1 := round_abs_bound ((q : ℝ) * σ (α i))
    have h2 : |σ (α i)| ≤ Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) := by
      rw [hE]; exact ring_hom_image_bounded_by_mahler_measure σ α i
    rw [abs_mul] at h1
    have h3 : |(q : ℝ)| * |σ (α i)| ≤ |(q : ℝ)| * Real.exp ((Module.finrank ℚ F : ℝ) * height_with_unity_prepended α) :=
      mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    nlinarith

end bounded_height_framework.diophantine_approximation_bounds_2.height_and_lattice_definitions
