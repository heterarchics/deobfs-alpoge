import Proofs.shimura_lattice_theta_series
import Proofs.symplectic_integer_pairing

namespace matrix_quadratic_forms

open ring_automorphism_lifting.K vanishing_ideal_cone_geometry Matrix

variable {g k m n : ℕ} {L : AddSubgroup (pair_of_rational_vectors (Fin g))} {a a' a'' b b' l t : pair_of_rational_vectors (Fin g)}

theorem eval_additive_on_positive_definite_manifold (a b : pair_of_rational_vectors (Fin g)) : replace_form (a + b) = replace_form a + replace_form b := by ext <;> simp [replace_form]

theorem eval_zero_matrix_quadratic_forms : replace_form (0 : pair_of_rational_vectors (Fin g)) = 0 := by ext <;> simp [replace_form]

theorem eval_smul_rat (c : ℚ) (a : pair_of_rational_vectors (Fin g)) : replace_form (c • a) = (c : ℝ) • replace_form a := by ext <;> simp [replace_form]

theorem eval_smul_nat (c : ℕ) (a : pair_of_rational_vectors (Fin g)) : replace_form (c • a) = (c : ℝ) • replace_form a := by ext <;> simp [replace_form]

theorem eval_inclusion (b : connected_decomposition_group_action (Fin g) m) : replace_form (scaled_rational_vector_pair b) = scaled_base_point b := by ext <;> simp [replace_form, scaled_rational_vector_pair, scaled_base_point]

theorem sym_via_eval (a b : pair_of_rational_vectors (Fin g)) : sym (replace_form a) (replace_form b) = alternating_dot_product a b := by simp [sym, alternating_dot_product, replace_form, dotProduct]

theorem pairing_add_left_matrix_quadratic_forms (a a' b : pair_of_rational_vectors (Fin g)) : alternating_dot_product (a + a') b = alternating_dot_product a b + alternating_dot_product a' b := by simp [alternating_dot_product]; ring

theorem pairing_add_right_matrix_quadratic_forms (a b b' : pair_of_rational_vectors (Fin g)) : alternating_dot_product a (b + b') = alternating_dot_product a b + alternating_dot_product a b' := by simp [alternating_dot_product]; ring

theorem pairing_smul_left_rat (c : ℚ) (a b : pair_of_rational_vectors (Fin g)) : alternating_dot_product (c • a) b = c * alternating_dot_product a b := by simp [alternating_dot_product]; ring

theorem pairing_smul_right_rat (c : ℚ) (a b : pair_of_rational_vectors (Fin g)) : alternating_dot_product a (c • b) = c * alternating_dot_product a b := by simp [alternating_dot_product]; ring

theorem pairing_smul_left_nat (c : ℕ) (a b : pair_of_rational_vectors (Fin g)) : alternating_dot_product (c • a) b = c * alternating_dot_product a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, pairing_smul_left_rat]

theorem pairing_smul_right_nat (c : ℕ) (a b : pair_of_rational_vectors (Fin g)) : alternating_dot_product a (c • b) = c * alternating_dot_product a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, pairing_smul_right_rat]

theorem pairing_antisymm_matrix_quadratic_forms_2 (a b : pair_of_rational_vectors (Fin g)) : alternating_dot_product a b = -alternating_dot_product b a := by simp [alternating_dot_product, dotProduct_comm]

theorem smul_inv_smul_2 (n₀ : n ≠ 0) (a : pair_of_rational_vectors (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def pair_to_element_conversion (l : (Fin g → ℤ) × (Fin g → ℤ)) : pair_of_rational_vectors (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem eval_pair_to_element (l : (Fin g → ℤ) × (Fin g → ℤ)) : replace_form (pair_to_element_conversion l) = energy_vector l := by
  ext <;> simp [replace_form, energy_vector, pair_to_element_conversion]

theorem mem_lattice_iff_exists_pair : a ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) ↔ ∃ l, a = pair_to_element_conversion l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [pair_to_element_conversion, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [pair_to_element_conversion]⟩, fun i _ => ⟨l.2 i, by simp [pair_to_element_conversion]⟩⟩

theorem pair_maps_into_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) : pair_to_element_conversion l ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) :=
  mem_lattice_iff_exists_pair.2 ⟨l, rfl⟩

theorem is_injective_matrix_quadratic_forms : Function.Injective (replace_form : pair_of_rational_vectors (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem pairing_is_integer_on_lattice_matrix_quadratic_forms (ha : a ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g)) (hb : b ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g)) : ∃ z : ℤ, alternating_dot_product a b = z := by
  obtain ⟨l, rfl⟩ := mem_lattice_iff_exists_pair.1 ha
  obtain ⟨l', rfl⟩ := mem_lattice_iff_exists_pair.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [alternating_dot_product, pair_to_element_conversion, dotProduct]⟩

theorem lattice_membership_via_pairing (h : ∀ l ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g), ∃ z : ℤ, alternating_dot_product l a = z) : a ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) := by
  obtain ⟨l, e⟩ := symplectic_integral_implies_lattice_element (x := replace_form a) fun l => (h _ (pair_maps_into_lattice l)).imp fun z hz => by
    rw [← eval_pair_to_element, sym_via_eval, hz, Rat.cast_intCast]
  exact mem_lattice_iff_exists_pair.2 ⟨l, is_injective_matrix_quadratic_forms (by rw [e, eval_pair_to_element])⟩

theorem rational_element_has_preimage_matrix_quadratic_forms {x : V (Fin g)} (h : IsRat x) : ∃ a, replace_form a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • pair_to_element_conversion l, by
    rw [eval_smul_rat, eval_pair_to_element, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_2 (a : pair_of_rational_vectors (Fin g)) : ∃ n ≠ 0, n • a ∈ integer_lattice_vanishing_ideal_cone_geometry (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem divisor_preserves_lattice_membership_matrix_quadratic_forms (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace row_op_closed_property
variable {u v : AddMonoid.End (pair_of_rational_vectors (Fin g) ⧸ L)}

theorem add (h : row_op_closed_property u n a a') (h' : row_op_closed_property u n b b') : row_op_closed_property u n (a + b) (a' + b') := by
  rw [row_op_closed_property, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem approx_nsmul (h : row_op_closed_property u n a a') (c : ℕ) : row_op_closed_property u n (c • a) (c • a') := by
  rw [row_op_closed_property, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem approx_rational_inverse (h : row_op_closed_property u (n * m) a a') : row_op_closed_property u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [row_op_closed_property, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : row_op_closed_property u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : row_op_closed_property u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [smul_inv_smul_2 (right_ne_zero_of_mul n₀)] using h.approx_rational_inverse.approx_nsmul c

theorem lattice_diff_in_lattice (h : row_op_closed_property u n a a') (h' : row_op_closed_property u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, smul_inv_smul_2 n₀, smul_inv_smul_2 n₀, add_neg_cancel_left]⟩

theorem approx_scalar_transfer (h : row_op_closed_property u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).approx_nsmul m
  rw [row_op_closed_property, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem almost_leq_of_scaled (h : row_op_closed_property (v * u) n a a'') (h' : row_op_closed_property u n a a') : row_op_closed_property v n a' a'' := by
  rw [row_op_closed_property, ← h', ← h]
  rfl

end row_op_closed_property

namespace shimura_data_matrix_quadratic_forms
variable {Γ : Subgroup (RingAut ℂ)} {X : shimura_data_matrix_quadratic_forms g k Γ} {σ : Γ}

variable (X) in
theorem exists_nonscalar_multiple_in_X_lattice (a : pair_of_rational_vectors (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := exists_nonscalar_multiple_in_lattice_matrix_quadratic_forms_2 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem pairing_is_integer_on_lattice_matrix_quadratic_forms (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, alternating_dot_product a b = z :=
  matrix_quadratic_forms.pairing_is_integer_on_lattice_matrix_quadratic_forms (X.le ha) (X.le hb)

theorem exists_equiv_data (σ : Γ) (n₀ : n ≠ 0) (a : pair_of_rational_vectors (Fin g)) : ∃ a', row_op_closed_property (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : pair_of_rational_vectors (Fin g)))
  exact ⟨n • y, by rw [row_op_closed_property, smul_comm, smul_inv_smul_2 n₀, hy]⟩

theorem row_op_closed_property.action_relation_divisor {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : row_op_closed_property (X.action σ) n a a') : row_op_closed_property (X.action σ) m a a' :=
  h.mono n₀ hm

theorem action_relation_inverse (h : row_op_closed_property (X.action σ) n a a') : row_op_closed_property (X.action σ⁻¹) n a' a :=
  row_op_closed_property.almost_leq_of_scaled (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem action_relation_lattice_preservation (σ : Γ) (n₀ : n ≠ 0) (a' : pair_of_rational_vectors (Fin g)) :
    ∃ a, row_op_closed_property (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (exists_equiv_data σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using action_relation_inverse h, fun _ => h.approx_scalar_transfer n₀⟩

theorem action_relation_ex_compatibility {b b' : pair_of_rational_vectors (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : row_op_closed_property (X.action σ) (2 * n) a a') (h' : row_op_closed_property (X.action σ) (2 * n) b b') :
    σ.1 (ex (alternating_dot_product a b : ℚ)) = ex (alternating_dot_product a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := exists_equiv_data (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := exists_equiv_data (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.lattice_diff_in_lattice (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.lattice_diff_in_lattice (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := pairing_is_integer_on_lattice_matrix_quadratic_forms (h.approx_scalar_transfer n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := pairing_is_integer_on_lattice_matrix_quadratic_forms hl (h'.approx_scalar_transfer n₁ hb)
  obtain ⟨z₃, h₃⟩ := pairing_is_integer_on_lattice_matrix_quadratic_forms hl hl'
  refine approximation_hypotheses_valuation_definitions.ex_periodic_mod_two (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [pairing_smul_left_nat] at h₁
  rw [pairing_smul_right_nat] at h₂
  simp only [pairing_add_left_matrix_quadratic_forms, pairing_add_right_matrix_quadratic_forms, pairing_smul_left_nat, pairing_smul_right_nat, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end shimura_data_matrix_quadratic_forms

end matrix_quadratic_forms
