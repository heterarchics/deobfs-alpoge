import Proofs.witt_vector_constant_coeff

noncomputable section
namespace bounded_height_framework.D
open Polynomial

section
variable {K : Type} [Field K]
def nnreal_weighted_index (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

end

def ceiling_quotient_formula (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

end bounded_height_framework.D

end

noncomputable section
namespace bounded_height_framework.D
open Polynomial

namespace nnreal_weighted_index
variable {K : Type} [Field K] {a : ℕ}

theorem zero_2 (n : ℤ) : nnreal_weighted_index a n (0 : K[X][X]) := by
  intro i h
  simp at h

theorem mul {n m : ℤ} {u v : K[X][X]} (hu : nnreal_weighted_index a n u) (boolean_component_weight : nnreal_weighted_index a m v) :
    nnreal_weighted_index a (n + m) (u * v) := by
  intro k hk
  rw [coeff_mul] at hk ⊢
  obtain ⟨x, hx, hx0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
  have hxk : x.1 + x.2 = k := by simpa using hx
  have h1 := hu x.1 (left_ne_zero_of_mul hx0)
  have h2 := boolean_component_weight x.2 (right_ne_zero_of_mul hx0)
  have hak : (a : ℤ) * k = a * x.1 + a * x.2 := by rw [← hxk]; push_cast; ring
  have hnn : 0 ≤ n + m - a * k := by
    have : (0 : ℤ) ≤ (u.coeff x.1).natDegree := Nat.cast_nonneg _
    have : (0 : ℤ) ≤ (v.coeff x.2).natDegree := Nat.cast_nonneg _
    linarith
  have hB : ((n + m - a * k).toNat : ℤ) = n + m - a * k := Int.toNat_of_nonneg hnn
  have hle : (∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree ≤
      (n + m - a * k).toNat := by
    apply natDegree_sum_le_of_forall_le
    intro y hy
    have hyk : y.1 + y.2 = k := by simpa using hy
    by_cases hy0 : u.coeff y.1 * v.coeff y.2 = 0
    · rw [hy0, natDegree_zero]; exact Nat.zero_le _
    · have g1 := hu y.1 (left_ne_zero_of_mul hy0)
      have g2 := boolean_component_weight y.2 (right_ne_zero_of_mul hy0)
      have h_a_le_k : (a : ℤ) * k = a * y.1 + a * y.2 := by rw [← hyk]; push_cast; ring
      have hm := natDegree_mul_le (p := u.coeff y.1) (q := v.coeff y.2)
      have hm' : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤
          (u.coeff y.1).natDegree + (v.coeff y.2).natDegree := by exact_mod_cast hm
      have : (((u.coeff y.1) * (v.coeff y.2)).natDegree : ℤ) ≤ (n + m - a * k).toNat := by
        rw [hB]; linarith
      exact_mod_cast this
  have : ((∑ y ∈ Finset.HasAntidiagonal.antidiagonal k, u.coeff y.1 * v.coeff y.2).natDegree : ℤ) ≤
      (n + m - a * k).toNat := by exact_mod_cast hle
  linarith

theorem mono {n m : ℤ} {u : K[X][X]} (h : n ≤ m) (hu : nnreal_weighted_index a n u) : nnreal_weighted_index a m u := by
  intro i hi
  have := hu i hi
  linarith

end nnreal_weighted_index

end bounded_height_framework.D

end

noncomputable section
namespace bounded_height_framework.D
open Polynomial

abbrev complex_p_adic_instances (K : Type) [CommRing K] := MvPolynomial (Fin 3 × Fin 2) K
def witt_vector_generator_root_height_bounds_3_3 (p : ℕ) (K : Type) [CommRing K] : Fin 3 → WittVector p (complex_p_adic_instances K) := fun j =>
  WittVector.mk p fun i => if i = 0 then MvPolynomial.X (j, 0) else if i =
      1 then MvPolynomial.X (j, 1) else 0
def rename_to_witt_alg_hom (K : Type) [CommRing K] : MvPolynomial (Fin 3) K →ₐ[K] complex_p_adic_instances K :=
  MvPolynomial.rename fun j => (j, 0)
def weight_vector_root_height_bounds_3_4 (a : ℕ) : Fin 3 → ℕ := ![1, a, 1]

section
variable {K : Type} [Field K]
end

end bounded_height_framework.D

end

noncomputable section
namespace bounded_height_framework.D
open Polynomial NumberField

section Ring
variable {R : Type} [CommRing R]

def degree_bound_root_height_bounds_3 (A T : ℕ) (u : R[X][X]) : Prop := u.natDegree ≤ A ∧ ∀ i, (u.coeff i).natDegree ≤ T

def coeff_pair_root_height_bounds_3 (P : R[X][X]) (e : ℕ × ℕ) : R := (P.coeff e.1).coeff e.2

end Ring

end bounded_height_framework.D

end

noncomputable section
namespace bounded_height_framework.D
open Polynomial NumberField

variable {F : Type} [Field F] [NumberField F]

private theorem house_nonneg_root_height_bounds_3_2 (x : 𝓞 F) : 0 ≤ house (x : F) := by
  unfold house
  exact norm_nonneg _

private theorem house_zero_root_height_bounds_3_2 : house ((0 : 𝓞 F) : F) = 0 := by
  rw [show ((0 : 𝓞 F) : F) = 0 from map_zero (algebraMap (𝓞 F) F)]
  unfold house
  simp

private theorem house_add_le_root_height_bounds_3_4 (x y : 𝓞 F) : house ((x + y : 𝓞 F) : F) ≤
    house (x : F) + house (y : F) := by
  rw [show ((x + y : 𝓞 F) : F) = (x : F) + (y : F) from map_add (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_add]
  exact norm_add_le _ _

private theorem house_mul_le_root_height_bounds_3_4 (x y : 𝓞 F) : house ((x * y : 𝓞 F) : F) ≤
    house (x : F) * house (y : F) := by
  rw [show ((x * y : 𝓞 F) : F) = (x : F) * (y : F) from map_mul (algebraMap (𝓞 F) F) x y]
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

private theorem house_sum_le_sum_house_root_height_bounds_3 {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) :
    house (((∑ i ∈ s, f i : 𝓞 F)) : F) ≤ ∑ i ∈ s, house ((f i : 𝓞 F) : F) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; rw [house_zero_root_height_bounds_3_2]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact (house_add_le_root_height_bounds_3_4 _ _).trans (by linarith)

def bounded_coeff_house (P : (𝓞 F)[X][X]) (B : ℝ) : Prop := ∀ e : ℕ × ℕ, house ((coeff_pair_root_height_bounds_3 P e : 𝓞 F) : F) ≤ B

theorem bounded_coeff_house.mono {P : (𝓞 F)[X][X]} {B B' : ℝ} (h : bounded_coeff_house P B) (hB : B ≤ B') :
    bounded_coeff_house P B' :=
  fun e => (h e).trans hB

theorem bounded_coeff_house.nonneg_s {P : (𝓞 F)[X][X]} {B : ℝ} (h : bounded_coeff_house P B) : 0 ≤ B :=
  (house_nonneg_root_height_bounds_3_2 _).trans (h (0, 0))

private theorem antidiagonal_count_bound (i A : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) ≤ A + 1 := by
  rw [Finset.sum_boole]
  have h : ((Finset.HasAntidiagonal.antidiagonal i).filter (fun x => x.1 ≤ A)).card ≤
      (Finset.range (A + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_range] at hx ⊢
      omega
    · intro x hx y hy hxy
      simp only [Finset.coe_filter, Set.mem_setOf_eq,
          Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      exact Prod.ext hxy (by simp only at hxy; omega)
  rw [Finset.card_range] at h
  exact_mod_cast h

private theorem antidiagonal_count_nonneg (i A : ℕ) :
    0 ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0) :=
  Finset.sum_nonneg fun x _ => by split_ifs <;> norm_num

theorem bounded_coeff_house.mul {P Q : (𝓞 F)[X][X]} {A T : ℕ} {B C : ℝ} (height_product_bound_height_invariance_and_dependence : degree_bound_root_height_bounds_3 A T P)
    (hP : bounded_coeff_house P B)
    (hQ : bounded_coeff_house Q C) : bounded_coeff_house (P * Q) ((A + 1) * (T + 1) * (B * C)) := by
  rintro ⟨i, j⟩
  have hB := hP.nonneg_s
  have hC := hQ.nonneg_s
  have log_height_bound : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
      ∀ y ∈ Finset.HasAntidiagonal.antidiagonal j,
      house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) ≤
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) := by
    intro x _ y _
    by_cases hx : x.1 ≤ A
    · by_cases hy : y.1 ≤ T
      · rw [if_pos hx, if_pos hy, one_mul, one_mul]
        exact (house_mul_le_root_height_bounds_3_4 _ _).trans
          (mul_le_mul (hP (x.1, y.1)) (hQ (x.2, y.2)) (house_nonneg_root_height_bounds_3_2 _) hB)
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (height_product_bound_height_invariance_and_dependence.2 x.1) (not_le.1 hy)),
            zero_mul,
          house_zero_root_height_bounds_3_2, if_neg hy]
        simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt height_product_bound_height_invariance_and_dependence.1 (not_le.1 hx)),
          Polynomial.coeff_zero,
        zero_mul, house_zero_root_height_bounds_3_2, if_neg hx]
      simp
  unfold coeff_pair_root_height_bounds_3
  simp only [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  calc _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        house ((((P.coeff x.1).coeff y.1 * (Q.coeff x.2).coeff y.2 : 𝓞 F)) : F) :=
        (house_sum_le_sum_house_root_height_bounds_3 _ _).trans (Finset.sum_le_sum fun x _ => house_sum_le_sum_house_root_height_bounds_3 _ _)
    _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal j,
        (if x.1 ≤ A then (1 : ℝ) else 0) * (if y.1 ≤ T then (1 : ℝ) else 0) * (B * C) :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => log_height_bound x hx y hy
    _ = (∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, (if x.1 ≤ A then (1 : ℝ) else 0)) *
        (∑ y ∈ Finset.HasAntidiagonal.antidiagonal j, (if y.1 ≤ T then (1 : ℝ) else 0)) *
            (B * C) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul (mul_le_mul (antidiagonal_count_bound i A) (antidiagonal_count_bound j T)
          (antidiagonal_count_nonneg j T) (by positivity)) le_rfl (mul_nonneg hB hC)
              (by positivity)

section Box
variable {R : Type} [CommRing R]

theorem degree_bound_root_height_bounds_3.mono {A T A' T' : ℕ} {u : R[X][X]} (h : degree_bound_root_height_bounds_3 A T u) (hA : A ≤ A') (hT : T ≤ T') :
    degree_bound_root_height_bounds_3 A' T' u :=
  ⟨h.1.trans hA, fun i => (h.2 i).trans hT⟩

end Box

end bounded_height_framework.D

end
