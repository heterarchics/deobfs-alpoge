module
public import Proofs.multi_level_vanishing_bounds
public import Proofs.theta_series_gaussian_bound
public import Mathlib.Computability.Partrec

@[expose] public section

namespace bounded_height_framework.gaussian_theta_transformations.additive_pair_structure

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem primrec_two_nat_pow_exponential_and_computability_lemmas : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_nat_factorial_exponential_and_computability_lemmas : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem bound_expression_is_primitive_recursive : Primrec bound_expression := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp .id (.const 2))) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_two_nat_pow_exponential_and_computability_lemmas.comp h2 .id) (.const 1))

private theorem primrec_sum_range_frame_existence_vanishing_bounds {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrec_compose_pred (hg : Primrec g) : Primrec fun a => triangular_number_frame_existence_vanishing_bounds (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem primrec_eight_times_square (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp hM (.const 2))

private theorem primrec_binary_composition_gM (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => factorial_power_bound_frame_existence_vanishing_bounds_2 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := primrec_two_nat_pow_exponential_and_computability_lemmas.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_nat_factorial_exponential_and_computability_lemmas.comp hp)
    (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (primrec_eight_times_square hM) hp)) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (primrec_eight_times_square hM) (.const 2))

private theorem primrec_five_arg_composition (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => exponential_base (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (primrec_binary_composition_gM hg hM))
    (primrec_eight_times_square hM)) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (primrec_compose_pred hg))

private theorem primrec_five_arg_composition_alt (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => exponent_count_frame_existence_vanishing_bounds (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (primrec_five_arg_composition hg hM hr hk hC) (.const 1))

private theorem primrec_seven_arg_composition (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => tower_bound_frame_existence_vanishing_bounds (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := primrec_compose_pred hg
  have hW := primrec_five_arg_composition_alt hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (triangular_number_frame_existence_vanishing_bounds (g a) * r a) :=
    primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ triangular_number_frame_existence_vanishing_bounds (g a) * H a) ^ exponent_count_frame_existence_vanishing_bounds (g a) (M a) (r a) (k a) (C a) :=
    primrec_two_nat_pow_exponential_and_computability_lemmas.comp (Primrec.nat_mul.comp (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (exponent_count_frame_existence_vanishing_bounds (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + triangular_number_frame_existence_vanishing_bounds (g a)) * exponent_count_frame_existence_vanishing_bounds (g a) (M a) (r a) (k a) (C a) + triangular_number_frame_existence_vanishing_bounds (g a) * r a) :=
    primrec_two_nat_pow_exponential_and_computability_lemmas.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem primrec_seven_arg_composition_alt (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => aux_product_bound (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => exponential_base (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    primrec_two_nat_pow_exponential_and_computability_lemmas.comp (primrec_five_arg_composition hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (primrec_seven_arg_composition hg hM hr hk hH hE hC) (.const 1))

private theorem primrec_eight_arg_composition (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => aux_sum_bound (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => triangular_number_frame_existence_vanishing_bounds (g a) + 2 := Primrec.nat_add.comp (primrec_compose_pred hg) (.const 2)
  have hW := primrec_five_arg_composition_alt hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (primrec_seven_arg_composition_alt hg hM hr hk hH hE hC) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp hδ hW))

private theorem primrec_of_frame_existence_vanishing_bounds_2 : Primrec exponent_factor_b :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_compose_pred .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem primrec_of_frame_existence_vanishing_bounds_3 : Primrec exponent_factor_c :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_compose_pred .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_of_frame_existence_vanishing_bounds_2)
      (Primrec.nat_mul.comp (.const 2) (primrec_compose_pred .id))) (.const 4))

private theorem primrec_of_frame_existence_vanishing_bounds_4 : Primrec factorial_power_bound_b :=
  Primrec.nat_mul.comp (primrec_nat_factorial_exponential_and_computability_lemmas.comp (Primrec.nat_add.comp (primrec_compose_pred .id) (.const 1)))
    (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_compose_pred .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_of_frame_existence_vanishing_bounds_2)
        (Primrec.nat_mul.comp (.const 2) (primrec_compose_pred .id))) (.const 4))))

private theorem primrec_of_frame_existence_vanishing_bounds_5 : Primrec exponent_factor_a :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_compose_pred .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem primrec_of_frame_existence_vanishing_bounds_6 : Primrec factorial_power_bound_frame_existence_vanishing_bounds_3 :=
  Primrec.nat_mul.comp primrec_nat_factorial_exponential_and_computability_lemmas (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_compose_pred .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem primrec2_of : Primrec₂ explicit_height_constant_gaussian_theta_transformations := by
  have hD : Primrec fun p : ℕ × ℕ => bound_expression p.1 ^ 2 :=
    primrec_two_nat_pow_exponential_and_computability_lemmas.comp (bound_expression_is_primitive_recursive.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * bound_expression p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_two_nat_pow_exponential_and_computability_lemmas.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (primrec_two_nat_pow_exponential_and_computability_lemmas.comp .snd (.const 2))) hD) (.const 1)

private theorem primrec2_of_composed : Primrec₂ (iterate_Q explicit_height_constant_gaussian_theta_transformations) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (explicit_height_constant_gaussian_theta_transformations p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) primrec2_of
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (explicit_height_constant_gaussian_theta_transformations (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (primrec2_of.comp hg' hM)
  have hD := primrec_compose_pred hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrec_eight_arg_composition hg hM (.const 1) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) hg) (.const 0) hC (.const 1))
    (primrec_eight_arg_composition hg hM (primrec_of_frame_existence_vanishing_bounds_2.comp hg) (primrec_of_frame_existence_vanishing_bounds_4.comp hg) (primrec_of_frame_existence_vanishing_bounds_3.comp hg) hC
      (primrec_two_nat_pow_exponential_and_computability_lemmas.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (primrec_eight_arg_composition hg hM (Primrec.nat_add.comp hg (.const 2)) (primrec_of_frame_existence_vanishing_bounds_6.comp hg) (primrec_of_frame_existence_vanishing_bounds_5.comp hg)
      hC (primrec_two_nat_pow_exponential_and_computability_lemmas.comp hM hg)))
    (primrec_eight_arg_composition hg' hM (.const 1) (primrec_two_nat_pow_exponential_and_computability_lemmas.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computable_of_frame_existence_vanishing_bounds : Computable (double_sum_bound_frame_existence_vanishing_bounds explicit_height_constant_gaussian_theta_transformations) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), iterate_Q explicit_height_constant_gaussian_theta_transformations g M :=
    (primrec_sum_range_frame_existence_vanishing_bounds primrec2_of_composed).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((primrec_sum_range_frame_existence_vanishing_bounds h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end bounded_height_framework.gaussian_theta_transformations.additive_pair_structure
