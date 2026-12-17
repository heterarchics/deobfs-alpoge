module
public import Proofs.sparse_poly_complexity
public import Proofs.bounded_subring_height

@[expose] public section

noncomputable section

namespace bounded_height_framework.linear_recurrence_and_polynomial_bounds
open bounded_height_framework.V.algebraic_independence_bounding NumberField diophantine_approximation_height_bounds Polynomial
open scoped Polynomial.Bivariate

section Point
variable {F : Type} [Field F] [NumberField F] {J : ℝ}

def height_scaled_ceil (J : ℝ) (x : F) : ℕ := ⌈ht x / max 1 J⌉₊

omit [NumberField F] in
private theorem max_one_J_positive (J : ℝ) : (0 : ℝ) < max 1 J := lt_of_lt_of_le one_pos (le_max_left _ _)

omit [NumberField F] in
private theorem log_two_le_max_one_J (J : ℝ) : Real.log 2 ≤ max 1 J := by
  have h := Real.log_le_sub_one_of_pos (x := 2) (by norm_num)
  linarith [le_max_left 1 J]

theorem height_scaled_ceil_le_iff {x : F} {n : ℕ} : height_scaled_ceil J x ≤ n ↔ ht x ≤ n * max 1 J := by
  rw [height_scaled_ceil, Nat.ceil_le, div_le_iff₀ (max_one_J_positive J)]

theorem height_scaled_mul_subadditive (x y : F) : height_scaled_ceil J (x * y) ≤ height_scaled_ceil J x + height_scaled_ceil J y := by
  rw [height_scaled_ceil_le_iff]
  have hx := (height_scaled_ceil_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (height_scaled_ceil_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [height_mul_le_add_height_bound_algebraic_independence x y]

theorem height_scaled_add_subadditive (x y : F) : height_scaled_ceil J (x + y) ≤ height_scaled_ceil J x + height_scaled_ceil J y + 1 := by
  rw [height_scaled_ceil_le_iff]
  have hx := (height_scaled_ceil_le_iff (J := J) (x := x)).mp le_rfl
  have hy := (height_scaled_ceil_le_iff (J := J) (x := y)).mp le_rfl
  push_cast
  linarith [height_add_le_log2_add_height_bound_algebraic_independence x y, log_two_le_max_one_J J]

variable (F J) in
def make_size_from_height_scaled : subadditive_monotone_functional F where
  size := height_scaled_ceil J
  size_zero := by simp [height_scaled_ceil]
  size_one := by simp [height_scaled_ceil]
  size_neg x := by simp [height_scaled_ceil]
  size_mul := height_scaled_mul_subadditive
  size_add_le_max := height_scaled_add_subadditive

theorem size_from_height_scaled_le_iff {x : F} {n : ℕ} : (make_size_from_height_scaled F J).size x ≤ n ↔ ht x ≤ n * max 1 J := height_scaled_ceil_le_iff

@[simp] theorem size_inv_eq_size (x : F) : (make_size_from_height_scaled F J).size x⁻¹ = (make_size_from_height_scaled F J).size x := by
  simp only [make_size_from_height_scaled, height_scaled_ceil, height_inv_eq_height_bound_algebraic_independence]

theorem size_div_le_add (x y : F) :
    (make_size_from_height_scaled F J).size (x / y) ≤ (make_size_from_height_scaled F J).size x + (make_size_from_height_scaled F J).size y := by
  rw [div_eq_mul_inv]
  exact ((make_size_from_height_scaled F J).size_mul x y⁻¹).trans (by rw [size_inv_eq_size])

theorem size_inv_nat_le (j : ℕ) : (make_size_from_height_scaled F J).size (algebraMap ℚ F (j : ℚ)⁻¹) ≤ j := by
  rw [map_inv₀, map_natCast, size_inv_eq_size]
  exact (make_size_from_height_scaled F J).size_nat_bound j

theorem size_nat_le_of_log_bound {N n : ℕ} (h : Real.log N ≤ n * max 1 J) : (make_size_from_height_scaled F J).size (N : F) ≤ n := by
  rw [size_from_height_scaled_le_iff]
  exact (height_nat_le_n_height_bound_transcendence N).trans h

end Point

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}

def def_family_size (x : bounded_subring_linear_recurrence_and_polynomial_bounds F H) : ℕ := sInf {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}

private theorem bound_monotone_in_Lambda {x : bounded_subring_linear_recurrence_and_polynomial_bounds F H} {m n : ℕ} (hmn : m ≤ n)
    (hm : ∀ o, ht (x.1 o) ≤ m * max 1 (H o)) : ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := fun o =>
  (hm o).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (max_one_J_positive (H o)).le)

private theorem height_bound_set_nonempty (x : bounded_subring_linear_recurrence_and_polynomial_bounds F H) :
    {n : ℕ | ∀ o, ht (x.1 o) ≤ n * max 1 (H o)}.Nonempty := by
  obtain ⟨C, hC⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.mp x.2
  exact ⟨⌈C⌉₊, fun o => (hC o).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (max_one_J_positive (H o)).le)⟩

theorem family_size_le_iff {x : bounded_subring_linear_recurrence_and_polynomial_bounds F H} {n : ℕ} :
    def_family_size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) :=
  ⟨fun h => bound_monotone_in_Lambda h (Nat.sInf_mem (height_bound_set_nonempty x)), fun h => Nat.sInf_le h⟩

theorem family_size_zero : def_family_size (0 : bounded_subring_linear_recurrence_and_polynomial_bounds F H) = 0 :=
  Nat.le_zero.mp (family_size_le_iff.mpr fun o => by simp)

theorem family_size_one : def_family_size (1 : bounded_subring_linear_recurrence_and_polynomial_bounds F H) = 0 :=
  Nat.le_zero.mp (family_size_le_iff.mpr fun o => by simp)

theorem family_size_neg (x : bounded_subring_linear_recurrence_and_polynomial_bounds F H) : def_family_size (-x) = def_family_size x := by
  refine le_antisymm (family_size_le_iff.mpr fun o => ?_) (family_size_le_iff.mpr fun o => ?_)
  · simpa using family_size_le_iff.mp (le_refl (def_family_size x)) o
  · simpa using family_size_le_iff.mp (le_refl (def_family_size (-x))) o

theorem family_size_mul_le (x y : bounded_subring_linear_recurrence_and_polynomial_bounds F H) : def_family_size (x * y) ≤ def_family_size x + def_family_size y := by
  refine family_size_le_iff.mpr fun o => ?_
  have hx := family_size_le_iff.mp (le_refl (def_family_size x)) o
  have hy := family_size_le_iff.mp (le_refl (def_family_size y)) o
  have h := height_mul_le_add_height_bound_algebraic_independence (x.1 o) (y.1 o)
  show ht (x.1 o * y.1 o) ≤ ((def_family_size x + def_family_size y : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

theorem family_size_add_le (x y : bounded_subring_linear_recurrence_and_polynomial_bounds F H) : def_family_size (x + y) ≤ def_family_size x + def_family_size y + 1 := by
  refine family_size_le_iff.mpr fun o => ?_
  have hx := family_size_le_iff.mp (le_refl (def_family_size x)) o
  have hy := family_size_le_iff.mp (le_refl (def_family_size y)) o
  have h := height_add_le_log2_add_height_bound_algebraic_independence (x.1 o) (y.1 o)
  have h2 := log_two_le_max_one_J (H o)
  show ht (x.1 o + y.1 o) ≤ ((def_family_size x + def_family_size y + 1 : ℕ) : ℝ) * max 1 (H o)
  push_cast
  linarith

variable (F H) in
def fiberwise_size_bounds : subadditive_monotone_functional (bounded_subring_linear_recurrence_and_polynomial_bounds F H) where
  size := def_family_size
  size_zero := family_size_zero
  size_one := family_size_one
  size_neg := family_size_neg
  size_mul := family_size_mul_le
  size_add_le_max := family_size_add_le

namespace fiberwise_size_bounds

theorem instance_size_le_iff {x : bounded_subring_linear_recurrence_and_polynomial_bounds F H} {n : ℕ} :
    (fiberwise_size_bounds F H).size x ≤ n ↔ ∀ o, ht (x.1 o) ≤ n * max 1 (H o) := family_size_le_iff

theorem instance_size_le_iff_component {x : bounded_subring_linear_recurrence_and_polynomial_bounds F H} {n : ℕ} :
    (fiberwise_size_bounds F H).size x ≤ n ↔ ∀ o, (make_size_from_height_scaled (F o) (H o)).size (x.1 o) ≤ n := by
  rw [instance_size_le_iff]
  exact forall_congr' fun o => size_from_height_scaled_le_iff.symm

private theorem natDegree_bound_via_injective_fibers {R : Type*} [CommRing R] {S : Ω → Type*} [∀ o, CommRing (S o)]
    (f : ∀ o, R →+* S o) (hf : ∀ r, (∀ o, f o r = 0) → r = 0) {p : R[X]} {d : ℕ}
    (hp : ∀ o, (p.map (f o)).natDegree ≤ d) : p.natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro N hN
  refine hf _ fun o => ?_
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt ((hp o).trans_lt hN)

private theorem vanishing_ideal_kills_chart_eval {r : bounded_subring_linear_recurrence_and_polynomial_bounds F H} (hr : ∀ o, bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o r = 0) : r = 0 :=
  Subtype.ext (funext fun o => by simpa using hr o)

private theorem polynomial_map_injective_fiberwise_size_bounds {q : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]}
    (hq : ∀ o, q.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o) = 0) : q = 0 := by
  refine Polynomial.ext fun k => ?_
  rw [coeff_zero]
  refine vanishing_ideal_kills_chart_eval (F := F) (H := H) fun o => ?_
  rw [← coeff_map, hq o, coeff_zero]

section Level
variable {G : ℕ → ℕ} (hG : good_function_structure_probabilistic_independence_bounds G) {i b : ℕ}
include hG

theorem size_bound_univariate {p : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X]}
    (hp : ∀ o, (make_size_from_height_scaled (F o) (H o)).product_ball.size (p.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) ≤ G^[i] b) :
    (fiberwise_size_bounds F H).product_ball.size p ≤ G^[i + 2] b := by
  have hp' : ∀ o, (p.map (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)).natDegree ≤ G^[i] b := fun o =>
    (make_size_from_height_scaled (F o) (H o)).natDegree_bounded_by_family hG (hp o)
  have total_coeff_degree : p.natDegree ≤ G^[i] b :=
    natDegree_bound_via_injective_fibers (S := F) (fun o => bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o) (fun r hr => vanishing_ideal_kills_chart_eval hr) hp'
  refine (fiberwise_size_bounds F H).poly_size_bound_from_degree_and_coeffs hG (hG.up total_coeff_degree (Nat.le_succ i)) fun k => ?_
  refine instance_size_le_iff_component.mpr fun o => ?_
  have h := (make_size_from_height_scaled (F o) (H o)).coeff_bound_via_house hG (hp o) k
  rw [coeff_map] at h
  exact h

theorem size_bound_bivariate {p : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y]}
    (hp : ∀ o, (make_size_from_height_scaled (F o) (H o)).half_module.size (p.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))) ≤ G^[i] b) :
    (fiberwise_size_bounds F H).half_module.size p ≤ G^[i + 4] b := by
  have hp' : ∀ o, (p.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))).natDegree ≤ G^[i] b := fun o =>
    (make_size_from_height_scaled (F o) (H o)).product_ball.natDegree_bounded_by_family hG (hp o)
  have total_coeff_degree : p.natDegree ≤ G^[i] b :=
    natDegree_bound_via_injective_fibers (S := fun o => (F o)[X]) (fun o => mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o))
      (fun q hq => polynomial_map_injective_fiberwise_size_bounds hq) hp'
  refine (fiberwise_size_bounds F H).product_ball.poly_size_bound_from_degree_and_coeffs hG (i := i + 3) (hG.up total_coeff_degree (by omega)) fun l => ?_
  refine size_bound_univariate hG (i := i + 1) fun o => ?_
  have h := (make_size_from_height_scaled (F o) (H o)).product_ball.coeff_bound_via_house hG (hp o) l
  rw [coeff_map] at h
  exact h

theorem basis_change_preserves_F (P : ∀ o, (F o)[X][Y]) (hP : ∀ o, (make_size_from_height_scaled (F o) (H o)).half_module.size (P o) ≤ G^[i] b) :
    ∃ p : (bounded_subring_linear_recurrence_and_polynomial_bounds F H)[X][Y], (∀ o, p.map (mapRingHom (bounded_subring_linear_recurrence_and_polynomial_bounds.gen_element_of_index_schanuel_main_existence o)) = P o) ∧
      (fiberwise_size_bounds F H).half_module.size p ≤ G^[i + 4] b := by
  have hc : ∀ o j, (make_size_from_height_scaled (F o) (H o)).product_ball.size ((P o).coeff j) ≤ G^[i + 1] b :=
    fun o j => (make_size_from_height_scaled (F o) (H o)).product_ball.coeff_bound_via_house hG (hP o) j
  have hmem : ∀ k j, (fun o => ((P o).coeff j).coeff k) ∈ bounded_subring_linear_recurrence_and_polynomial_bounds F H := fun k j =>
    bounded_subring_linear_recurrence_and_polynomial_bounds.mem_R_iff_zero.mpr ⟨(G^[i + 2] b : ℕ), fun o =>
      size_from_height_scaled_le_iff.mp ((make_size_from_height_scaled (F o) (H o)).coeff_bound_via_house hG (hc o j) k)⟩
  obtain ⟨Q, -, -, hQ⟩ := bounded_subring_linear_recurrence_and_polynomial_bounds.lift_bivariate_polynomial_coefficientwise P (G^[i + 1] b)
    (fun o => hG.up ((make_size_from_height_scaled (F o) (H o)).product_ball.natDegree_bounded_by_family hG (hP o)) (Nat.le_succ i))
    (fun o j => (make_size_from_height_scaled (F o) (H o)).natDegree_bounded_by_family hG (hc o j)) hmem
  exact ⟨Q, hQ, size_bound_bivariate hG fun o => by rw [hQ o]; exact hP o⟩

end Level

end fiberwise_size_bounds

end bounded_height_framework.linear_recurrence_and_polynomial_bounds
