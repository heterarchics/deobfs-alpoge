module
public import Proofs.elimination_option_reduction
public import Proofs.homogenize_height_bounds
public import Proofs.log_height_sum_bound_3
public import Proofs.monic_root_height_bound

@[expose] public section

noncomputable section
namespace bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
open MvPolynomial diophantine_approximation_height_bounds bounded_height_framework_2.V.primcodable_structure Height

namespace degree_shift_coefficient_bounds

variable {γ : Type}

def degree_shift_finsupp_embedding (D : ℕ) (s : γ →₀ ℕ) : Option γ →₀ ℕ :=
  Finsupp.single none (D - s.degree) + Finsupp.mapDomain some s

theorem degree_shift_embedding_injective (D : ℕ) : Function.Injective (degree_shift_finsupp_embedding (γ := γ) D) := by
  intro s t hst
  ext i
  have h := congrArg (fun u : Option γ →₀ ℕ => u (some i)) hst
  have hs := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) s i
  have ht := Finsupp.mapDomain_apply_of_injective (Option.some_injective γ) t i
  simp only [degree_shift_finsupp_embedding, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ite_false, zero_add] at h
  rw [hs, ht] at h
  exact h

theorem degree_shift_polynomial_expansion (D : ℕ) (b : MvPolynomial γ ℤ) :
    bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_mvpolynomial D b = ∑ s ∈ b.support, monomial (degree_shift_finsupp_embedding D s) (b.coeff s) := by
  unfold bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_mvpolynomial
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [rename_monomial, monomial_mul_monomial, mul_one]
  rfl

theorem coeff_sum_bound_under_injective_map {σ τ : Type} (S : Finset (σ →₀ ℕ)) (g : (σ →₀ ℕ) → (τ →₀ ℕ))
    (hg : Function.Injective g) (a : (σ →₀ ℕ) → ℤ) :
    ∑ t ∈ (∑ s ∈ S, monomial (g s) (a s)).support, |((∑ s ∈ S, monomial (g s) (a s)).coeff t : ℝ)| ≤
      ∑ s ∈ S, |(a s : ℝ)| := by
  classical
  set q := ∑ s ∈ S, monomial (g s) (a s)
  have hcoeff : ∀ s ∈ S, q.coeff (g s) = a s := by
    intro s hs
    simp only [q, coeff_sum, coeff_monomial]
    rw [Finset.sum_eq_single s (fun s' _ hs' => ite_eq_right_iff.mpr fun h => absurd (hg h) hs') (fun h => absurd hs h)]
    simp
  have hsub : q.support ⊆ S.image g := by
    intro t ht
    rw [MvPolynomial.mem_support_iff] at ht
    simp only [q, coeff_sum, coeff_monomial] at ht
    obtain ⟨s, hs, kernel_nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Finset.mem_image]
    exact ⟨s, hs, by by_contra h; exact kernel_nonzero (ite_eq_right_iff.mpr fun h' => absurd h' h)⟩
  calc ∑ t ∈ q.support, |(q.coeff t : ℝ)| ≤ ∑ t ∈ S.image g, |(q.coeff t : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    _ = ∑ s ∈ S, |(q.coeff (g s) : ℝ)| := Finset.sum_image fun s _ s' _ h => hg h
    _ = ∑ s ∈ S, |(a s : ℝ)| := Finset.sum_congr rfl fun s hs => by rw [hcoeff s hs]

theorem coeff_sum_bound_2_pow_height {B : ℕ} {b : MvPolynomial γ ℤ} (hb : bounded_height_number_field_conditions B b) :
    ∑ s ∈ (bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_mvpolynomial B b).support,
      |((bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_mvpolynomial B b).coeff s : ℝ)| ≤ 2 ^ B := by
  rw [degree_shift_polynomial_expansion]
  refine (coeff_sum_bound_under_injective_map _ _ (degree_shift_embedding_injective B) _).trans ?_
  calc ∑ s ∈ b.support, |(b.coeff s : ℝ)| = ((∑ s ∈ b.support, (b.coeff s).natAbs : ℕ) : ℝ) := by
        push_cast
        simp [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ 2 ^ B := by exact_mod_cast hb.2

end degree_shift_coefficient_bounds

open degree_shift_coefficient_bounds in
theorem opaque_height_bound_for_roots : degree_shift_coefficient_bounds := by
  classical
  intro γ F _ _ _ B P c α hP hp hα
  set p := P.map (aeval c).toRingHom with poly_map_exists
  set d : ℕ := Module.finrank ℚ F
  have hd : (0 : ℝ) < d := by exact_mod_cast Module.finrank_pos
  set h : Fin (p.natDegree + 1) → MvPolynomial (Option γ) ℤ :=
    fun e => bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_mvpolynomial B (P.coeff e)
  have hhom : ∀ e, (map (Int.castRingHom F) (h e)).IsHomogeneous B := fun e =>
    (bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_is_homogeneous_height_bounds_valuations fun s hs => (le_totalDegree hs).trans (hP e).1).map _
  set x : Option γ → F := fun o => o.elim 1 c
  have key := logHeight_eval_le hhom x
  have complex_sign_to_zmod2 : (fun e => eval x (map (Int.castRingHom F) (h e))) =
      fun e : Fin (p.natDegree + 1) => p.coeff e := by
    funext e
    rw [eval_map, bounded_height_framework_2.V.bounded_height_number_field_conditions.homogenize_eval_recovers_original]
    change _ = (P.map (aeval c).toRingHom).coeff e
    rw [Polynomial.coeff_map]
    simp [aeval_def]
  rw [complex_sign_to_zmod2] at key
  have hB := bounded_height_framework_2.V.bounded_height_number_field_conditions.mul_height_bound_by_coeff_sum (F := F) h (A := 2 ^ B)
    (one_le_pow₀ one_le_two) fun e => coeff_sum_bound_2_pow_height (hP e)
  have nonvanishing_log_representation : Real.log (max (mulHeightBound fun e => map (Int.castRingHom F) (h e)) 1) ≤
      B * d * Real.log 2 := by
    calc _ ≤ Real.log (((2 : ℝ) ^ B) ^ d) := Real.log_le_log (by positivity) (by exact_mod_cast hB)
      _ = B * d * Real.log 2 := by rw [Real.log_pow, Real.log_pow]; ring
  have hx : logHeight x ≤ ∑ j, logHeight₁ (c j) := by
    calc logHeight x = logHeight (x ∘ (Fintype.equivFin (Option γ)).symm) :=
          (logHeight_comp_equiv _ x).symm
      _ ≤ ∑ i, logHeight₁ ((x ∘ (Fintype.equivFin (Option γ)).symm) i) :=
          bounded_height_framework_2.V.bounded_height_number_field_conditions.log_height_le_sum_log_height_one_height_bounds_valuations _
      _ = ∑ o, logHeight₁ (x o) := Equiv.sum_comp _ fun o => logHeight₁ (x o)
      _ = ∑ j, logHeight₁ (c j) := by simp [Fintype.sum_option, x]
  have bounded_integral_power_and_root := bounded_height_framework_2.V.bounded_height_number_field_conditions.root_height_bound_for_number_fields F p α hp hα
  set S := ∑ j, logHeight₁ (c j)
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have path_extension_with_constraints : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h_log_two : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb_ne_zero : (B : ℝ) * logHeight x ≤ B * S := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg B)
  have hdl : ((B : ℝ) + 1) * d * Real.log 2 ≤ (B + 1) * d :=
    mul_le_of_le_one_right (by positivity) path_extension_with_constraints.le
  have h_log_height_bound_8 : logHeight₁ α ≤ ((B : ℝ) + 1) * (d + S) := by nlinarith
  have hsum : ∑ j, ht (c j) = S / d := by simp only [ht, S, Finset.sum_div]; rfl
  rw [hsum, ht]
  have heq : ((B : ℝ) + 1) * (1 + S / d) = (B + 1) * (d + S) / d := by field_simp
  rw [heq]
  exact div_le_div_of_nonneg_right h_log_height_bound_8 hd.le

end bounded_height_framework_2.diophantine_approximation_bounds.entropy_method_data.sub_equiv_mapped_inductive.option_elimination_reduction
