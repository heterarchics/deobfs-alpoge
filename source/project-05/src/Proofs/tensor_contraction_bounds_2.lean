module

public import Proofs.factorizable_edge_consistency
public import Proofs.weierstrass_metric_embedding

@[expose] public section

open Finset Filter

namespace entropy_decomposition_determinant

namespace weierstrass_curve_lattice_embedding

theorem four_fold_sum_reindex {M : Type} [AddCommMonoid M] {A : Fin 4 → Type} [∀ i, Fintype (A i)]
    (f : A 0 → A 1 → A 2 → A 3 → M) :
    ∑ y : ∀ i, A i, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ i, A i) ≃ A 0 × A 1 × A 2 × A 3 :=
    { toFun y := (y 0, y 1, y 2, y 3)
      invFun y := Fin.cons y.1 (Fin.cons y.2.1 (Fin.cons y.2.2.1 (Fin.cons y.2.2.2 finZeroElim)))
      left_inv y := by
        funext i
        fin_cases i <;> rfl
      right_inv _ := rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

variable {u : ℕ}

def tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) : ℤ :=
  ∑ y_sum_var, ∑ i₂₃, ∑ w_sum_idx, ∑ idx_sum_four, (t.table 0 (z (weierstrass_curve_four_element_enumeration 0)) y_sum_var w_sum_idx : ℤ) * (t.table 1 (z (weierstrass_curve_four_element_enumeration 1)) y_sum_var idx_sum_four : ℤ) *
    (t.table 2 (z (weierstrass_curve_four_element_enumeration 2)) i₂₃ idx_sum_four : ℤ) * (t.table 3 (z (weierstrass_curve_four_element_enumeration 3)) i₂₃ w_sum_idx : ℤ)

theorem tensor_contraction_equals_scaled_sum (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) :
    t.gen_element_of_index_schanuel_main_existence (fun v => z (weierstrass_curve_four_element_enumeration v)) = tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 t z / 2 ^ t.h := by
  simp [tensor_table_structure.gen_element_of_index_schanuel_main_existence, tensor_contraction_sum_weierstrass_curve_lattice_embedding_2]

theorem tensor_contraction_bound_weierstrass_curve_lattice_embedding_2 (t : tensor_table_structure u) (z : augmented_label → Fin (2 ^ u)) : |(tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 t z : ℝ)| ≤ 2 ^ (2 * u) := by
  have hs : ∀ s : SignType, |(s : ℝ)| ≤ 1 := fun s => by cases s <;> simp
  have hsum : ∀ {n : ℕ} {f : Fin n → ℝ} {b : ℝ}, (∀ i, |f i| ≤ b) → |∑ i, f i| ≤ n * b := fun h =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => h i).trans_eq (by simp))
  simp only [tensor_contraction_sum_weierstrass_curve_lattice_embedding_2, Int.cast_sum, Int.cast_mul, SignType.intCast_cast]
  refine (hsum fun _ => hsum fun _ => hsum fun _ => hsum (b := 1) fun _ => ?_).trans_eq ?_
  · simp only [abs_mul]
    refine le_of_le_of_eq (b := 1 * 1 * 1 * 1) ?_ (by norm_num)
    gcongr <;> exact hs _
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le t.hp
    have : u - t.p = d := by omega
    rw [this, show 2 * u = t.p + t.p + d + d by omega]
    push_cast
    ring

theorem tensor_contraction_rational_bounded (t : tensor_table_structure u) : integer_representable (fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 t z : ℚ))
    (edge_indicator four_element_lookup fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) := by
  refine integer_representable.factorizable_via_local_coefficients weierstrass_curve_four_element_enumeration (fun v x y => ![t.table 0 x (y 0) (y 2), t.table 1 x (y 0) (y 3),
    t.table 2 x (y 1) (y 3), t.table 3 x (y 1) (y 2)] v) (fun v x y y' hy => ?_) fun z => ?_
  · fin_cases v
    · simp [hy 0 false rfl, hy 2 false rfl]
    · simp [hy 0 true rfl, hy 3 false rfl]
    · simp [hy 1 false rfl, hy 3 true rfl]
    · simp [hy 1 true rfl, hy 2 true rfl]
  · simp only [tensor_contraction_sum_weierstrass_curve_lattice_embedding_2, Int.cast_sum, Int.cast_mul, Fin.prod_univ_four]
    exact (four_fold_sum_reindex (A := fun i => Fin (2 ^ ![t.p, t.p, u - t.p, u - t.p] i)) _).symm

theorem reindex_identity (z : augmented_label → Fin (2 ^ u)) : tensor_balance_indicator _ z = quadruple_equality_indicator u fun v => z (weierstrass_curve_four_element_enumeration v) := by
  rw [tensor_balance_indicator, quadruple_equality_indicator, Int.cast_ite, Int.cast_one, Int.cast_zero]
  exact if_congr (by simp [weierstrass_curve_four_element_enumeration, Fin.forall_fin_two, eq_comm]) rfl rfl

theorem sum_abs_bound_by_card {T : (augmented_label → Fin (2 ^ u)) → ℚ} {b : ℝ} (h : ∀ z, |(T z : ℝ)| ≤ b) :
    ∑ z, |(T z : ℝ)| ≤ 2 ^ (4 * u) * b :=
  (sum_le_sum fun z _ => h z).trans_eq (by simp [pow_mul'])

theorem exists_approximation_decomposition_weierstrass_curve_lattice_embedding {J C₀ : ℕ} (hu : 2 ≤ u) (left_kernel_of_one_minus_eps : (J : ℝ) ≤ 2 ^ u)
    (h : approximable_by_tables u J (1 / 2) (1 / 2 ^ ((C₀ + 5) * u))) :
    ∃ (L : Fin 3 → (augmented_label → Fin (2 ^ u)) → ℚ) (t : Fin J → tensor_table_structure u),
      L 0 = ∑ j, (2 / 2 ^ (t j).h : ℚ) • (fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 (t j) z : ℚ)) ∧
        matrix_split_data L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  obtain ⟨t, Z, morphism_evaluation_at_points⟩ := h
  set D : (augmented_label → Fin (2 ^ u)) → ℚ := ∑ j, (2 / 2 ^ (t j).h : ℚ) • fun z => (tensor_contraction_sum_weierstrass_curve_lattice_embedding_2 (t j) z : ℚ) with hD
  set Z' : (augmented_label → Fin (2 ^ u)) → ℚ := fun z => 2 * Z fun v => z (weierstrass_curve_four_element_enumeration v) with hZ'
  have h_etale_chart_2 : ∀ z, (D z : ℝ) = 2 * ∑ j, (t j).gen_element_of_index_schanuel_main_existence fun v => z (weierstrass_curve_four_element_enumeration v) := fun z => by
    simp only [hD, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tensor_contraction_equals_scaled_sum, mul_sum]
    push_cast
    exact sum_congr rfl fun j _ => by ring
  have h4 : (4 : ℝ) ≤ 2 ^ u := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ u := pow_le_pow_right₀ one_le_two hu
  have house_one_le_one_house_function_and_theta_polynomials : ∀ n : ℕ, (1 : ℝ) ≤ 2 ^ n := fun n => one_le_pow₀ one_le_two
  have hE : ∀ z, |((tensor_balance_indicator (Fin (2 ^ u)) - D - Z' :) z : ℝ)| ≤ 2 * (1 / 2 ^ ((C₀ + 5) * u)) := fun z => by
    have := morphism_evaluation_at_points fun v => z (weierstrass_curve_four_element_enumeration v)
    rw [abs_le] at this ⊢
    simp only [Pi.sub_apply, Rat.cast_sub, h_etale_chart_2, hZ', reindex_identity]
    push_cast
    constructor <;> linarith [this.1, this.2]
  have h_obtain_mid : ∀ z, |(D z : ℝ)| ≤ 2 * 2 ^ (3 * u) := fun z => by
    have h1 : ∀ j, |(t j).gen_element_of_index_schanuel_main_existence fun v => z (weierstrass_curve_four_element_enumeration v)| ≤ 2 ^ (2 * u) := fun j => by
      rw [tensor_contraction_equals_scaled_sum, abs_div, abs_of_pos (a := (2 : ℝ) ^ _) (by positivity)]
      exact (div_le_self (abs_nonneg _) (house_one_le_one_house_function_and_theta_polynomials _)).trans (tensor_contraction_bound_weierstrass_curve_lattice_embedding_2 _ _)
    have h2 := (abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun j _ => h1 j)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    rw [h_etale_chart_2, abs_mul, abs_two, show 3 * u = u + 2 * u by ring, pow_add]
    gcongr
    exact h2.trans (by gcongr)
  have h_le_to_nat : ∀ z, |(Z' z : ℝ)| ≤ 4 * 2 ^ (3 * u) := fun z => by
    have h1 := abs_le.1 (hE z)
    have h2 := abs_le.1 (h_obtain_mid z)
    have h3 : |(tensor_balance_indicator _ z : ℝ)| ≤ 1 := by
      unfold tensor_balance_indicator
      split_ifs <;> simp
    have h5 : (1 : ℝ) / 2 ^ ((C₀ + 5) * u) ≤ 1 := div_le_self zero_le_one (house_one_le_one_house_function_and_theta_polynomials _)
    have reduction_coordinate_height_dichotomy : (4 : ℝ) ≤ 2 ^ (3 * u) := h4.trans (pow_le_pow_right₀ one_le_two (by omega))
    simp only [Pi.sub_apply, Rat.cast_sub] at h1
    rw [abs_le] at h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have z_sub_x_ne_zero : (2 : ℝ) ^ (4 * u) * (4 * 2 ^ (3 * u)) ≤ 2 ^ (8 * u) := by
    rw [show 8 * u = 4 * u + (u + 3 * u) by ring, pow_add, pow_add]
    gcongr
  refine ⟨![D, tensor_balance_indicator _ - D - Z', Z'], t, rfl, ?_, fun z => ⟨_, rfl⟩, (sum_abs_bound_by_card hE).trans ?_,
    div_le_self zero_le_one (house_one_le_one_house_function_and_theta_polynomials _), house_one_le_one_house_function_and_theta_polynomials _, (sum_abs_bound_by_card h_obtain_mid).trans (le_trans (by gcongr; norm_num) z_sub_x_ne_zero),
    (sum_abs_bound_by_card h_le_to_nat).trans z_sub_x_ne_zero⟩
  · exact (add_assoc ..).trans (by simp)
  · rw [show (C₀ + 5) * u = C₀ * u + 4 * u + u by ring, pow_add, pow_add]
    field_simp
    linarith

end weierstrass_curve_lattice_embedding

end entropy_decomposition_determinant
