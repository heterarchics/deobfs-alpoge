import Proofs.gauss_valuation_norm

noncomputable section
namespace bounded_height_framework.valuation_derivation_core
open Classical bounded_height_framework.derivation_valuation_complex bounded_height_framework.valuation_derivation_framework

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem power_identity_half (q : ℝ) (n m : ℕ) (h : q * n = m) : pair_lift_map q ^ n = (1 / 2) ^ m := by
  rw [pair_lift_map, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul, h, Real.rpow_neg (by norm_num),
    Real.rpow_natCast, one_div, inv_pow]
theorem function_positivity (q : ℝ) : 0 < pair_lift_map q := Real.rpow_pos_of_pos two_pos _

section
variable {t : F} [approximation_class_valuation_derivation_core K t]
local notation "A" => unit_ball_subring_valuation_derivation_core K t
local notation "T" => twentieth_root_of_J K t
def data_struct.compatibility_condition_extension_data_boundedness (R : data_struct K t) (L : List (ℕ × A)) : Prop :=
  R.valuation_structure_valuation_core_properties 1 (fun _ => 1) ∧ R.valuation_structure_valuation_core_properties 1 R.T ∧ L.Forall fun q => R.valuation_structure_valuation_core_properties q.1 fun x => R.ρ x q.2
def permuted_u_nonzero (x z : A) : A := (x ^ 4 + 1 - T ^ 4 - z ^ 4) * (z ^ 4 - 1) + (x ^ 4 - T ^ 4) * T ^ 4 - (z ^ 4 - 1)
variable (K t) in
structure descent_data_structure_valuation_derivation_core_2 where
  (x z x' t' z' p : A)
  hp : p = z * x' - x * z'
  nested_aeval_evaluation_map : mem_gauss_valuation_set 1 x
  degree_shifted_map : mem_gauss_valuation_set 1 z
  h_renaming_exists : mem_gauss_valuation_set 2 x'
  gt' : mem_gauss_valuation_set 2 t'
  h_renaming_exists_2 : mem_gauss_valuation_set 2 z'
  gp : mem_gauss_valuation_set 2 p
  h_renaming_exists_3 : mem_gauss_valuation_set 2 (T * x' - x * t')
  exists_renaming_subgroup : mem_gauss_valuation_set 2 (z * t' - T * z')
  eq : x ^ 8 + 1 = T ^ 8 + z ^ 8
  derivative_of_power_sum_identity : x ^ 7 * x' = T ^ 7 * t' + z ^ 7 * z'
  speed : cross_pair_norm (p - x * z) < 1
  h2 : ‖(2 : K)‖ = 1 / 2
  spec : Spec K t
  red : ∀ L : List (ℕ × A), (L.Forall fun q => mem_gauss_valuation_set q.1 q.2) → ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L
  shift_join : ∀ (L : List (ℕ × A)) (μ π s y₀ y₁ : A), (L.Forall fun q => mem_gauss_valuation_set q.1 q.2) → element_in_image_of_embedding π → cross_pair_norm (2 : A) ≤ cross_pair_norm (μ ^ 4) →
    cross_pair_norm (z - 1) ≤ cross_pair_norm μ → cross_pair_norm (x - T) ≤ cross_pair_norm μ → cross_pair_norm (2 * μ ^ 2) < cross_pair_norm π → mem_gauss_valuation_set 3 y₀ → mem_gauss_valuation_set 3 y₁ →
    cross_pair_norm (permuted_u_nonzero x z * p - π * s - T ^ 7 * y₀ - y₁) < cross_pair_norm π → ∃ R : data_struct K t, R.compatibility_condition_extension_data_boundedness L ∧ ∃ y y', R.valuation_structure_valuation_core_properties 3 y ∧ R.valuation_structure_valuation_core_properties 3 y' ∧
      ∀ v, R.ρ v s = R.T v ^ 7 * y v + y' v

variable {D : Derivation K F F}
def extended_index_set (L : List (ℕ × A)) : Set (ℕ × F) := {(1, 1), (1, t)} ∪ (fun q : ℕ × A => (q.1, (q.2 : F))) '' {q | q ∈ L}
theorem extended_index_set_finite (L : List (ℕ × A)) : (extended_index_set L).Finite := (Set.toFinite _).union ((List.finite_toSet L).image _)
theorem Frame.map_4 {Φ : Frame D t} {L : List (ℕ × A)} (h : Φ.tendsto_cubic_bound (extended_index_set L)) (hL : L.Forall fun q => mem_gauss_valuation_set q.1 q.2) :
    ∃ o, (Φ.frame_construct o).compatibility_condition_extension_data_boundedness L := by
  have o : Φ.valuation_structure_valuation_core_properties 1 fun _ => 1 := h (1, 1) (Or.inl (Or.inl rfl)) (bounded_by_power_set.mono bounded_by_power_set.one_2 zero_le_one) (Le_implies_valuation_le approximation_norm_one.le)
  refine ⟨o, (Frame.valuation_structure_valuation_core_properties.frame_construct o o).congr fun x => residue_map_one_valuation_derivation_core.symm,
    Frame.valuation_structure_valuation_core_properties.frame_construct o (h (1, t) (Or.inl (Or.inr rfl)) bounded_by_power_set.twentieth_root_of_J (Le_implies_valuation_le valuation_t_le_one)), ?_⟩
  rw [List.forall_iff_forall_mem] at hL ⊢
  exact fun q hq => Frame.valuation_structure_valuation_core_properties.frame_construct o (h _ (Or.inr ⟨q, hq, rfl⟩) (hL q hq) (Le_implies_valuation_le q.2.2))

namespace descent_data_structure_valuation_derivation_core_2
variable (C : descent_data_structure_valuation_derivation_core_2 K t)
include C
theorem norm_of_two_eq_half : cross_pair_norm (2 : A) = 1 / 2 := valuation_two_eq_norm_two_valuation_derivation_core_2.trans C.h2
theorem two_nonzero : (2 : A) ≠ 0 := ne_zero_of_norm_pos (by rw [C.norm_of_two_eq_half]; norm_num)
theorem diff_eighth_powers : (C.z ^ 8 - 1) * C.p = T ^ 7 * -(C.z * (T * C.x' - C.x * C.t')) + C.x * C.z' := by
  rw [C.hp]; linear_combination -C.z * C.x' * C.eq + C.z * C.x * C.derivative_of_power_sum_identity
theorem valuation_bound_sum_T7 {y y' : A} (hy : mem_gauss_valuation_set 3 y) (hy' : mem_gauss_valuation_set 3 y') : max (cross_pair_norm y) (cross_pair_norm y') ≤ cross_pair_norm (T ^ 7 * y + y') := by
  refine le_of_not_gt fun h => ?_
  obtain ⟨c, hc, e⟩ := exists_unit_with_max_valuation y y'
  have c0 : c ≠ 0 := ne_zero_of_norm_pos (((norm_nonneg_valuation_derivation_core _).trans_lt h).trans_eq e.symm)
  obtain ⟨u, rfl, -, unit_determinant_in_group⟩ := hc.factor_unit_valuation_le ((le_max_left _ _).trans_eq e.symm)
  obtain ⟨u', rfl, -, h_int_div_coe_div⟩ := hc.factor_unit_valuation_le ((le_max_right _ _).trans_eq e.symm)
  obtain ⟨R, -, -, h1, h2⟩ := C.red [(3, u), (3, u')] ⟨unit_determinant_in_group _ hy, h_int_div_coe_div _ hy'⟩
  have h3 : cross_pair_norm (T ^ 7 * u + u') < 1 := hc.valuation_lt_of_unit_mul (((congrArg cross_pair_norm (by ring)).trans_lt h).trans_eq e.symm)
  have h4 : ∀ v, R.ρ v u = 0 ∧ R.ρ v u' = 0 := fun v => by
    have := R.z h3 v
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
    have b : R.ρ v u = 0 := valuation_structure_valuation_derivation_core.zero_2 (j := 3) (y := R.ρ v u') (R.theta_diff_in_valuation_subring v) (valuation_structure_valuation_derivation_core.Top_t_pow_t 7) (h1.1 v) (h2.1 v)
      (by c2 (R.G v).two, this) (by decide)
    exact ⟨b, by simpa [b] using this⟩
  exact (max_lt (hc.lower_tail_sup c0 ((R.ker _).2 fun v => (h4 v).1)) (hc.lower_tail_sup c0 ((R.ker _).2 fun v => (h4 v).2))).ne e.symm
theorem prod_X_over_list {π s y y' : A} (hπ : element_in_image_of_embedding π) (hy : mem_gauss_valuation_set 3 y) (hy' : mem_gauss_valuation_set 3 y') (h : cross_pair_norm (π * s - (T ^ 7 * y + y')) < cross_pair_norm π) :
    ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  have h1 := (C.valuation_bound_sum_T7 hy hy').trans ((congrArg cross_pair_norm (by ring)).trans_le (valuation_sub_le_max_valuation_derivation_core (valuation_mul_le_left π s) h.le))
  obtain ⟨u, rfl, -, unit_determinant_in_group⟩ := hπ.factor_unit_valuation_le ((le_max_left _ _).trans h1)
  obtain ⟨u', rfl, -, h_int_div_coe_div⟩ := hπ.factor_unit_valuation_le ((le_max_right _ _).trans h1)
  refine ⟨u, u', unit_determinant_in_group _ hy, h_int_div_coe_div _ hy', fun R v => ?_⟩
  have := R.z (hπ.valuation_lt_of_unit_mul (g := s - (T ^ 7 * u + u')) ((congrArg cross_pair_norm (by ring)).trans_lt h)) v
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, map_zero, map_ofNat] at this
  exact sub_eq_zero.1 this
theorem valuation_power_monotone {π s y y' : A} (hπ : element_in_image_of_embedding π) (hy : mem_gauss_valuation_set 3 y) (hy' : mem_gauss_valuation_set 3 y')
    (h : cross_pair_norm ((C.z ^ 8 - 1) * C.p - π * s - T ^ 7 * y - y') < cross_pair_norm π) :
    ∃ u u', mem_gauss_valuation_set 3 u ∧ mem_gauss_valuation_set 3 u' ∧ ∀ (R : data_struct K t) v, R.ρ v s = R.T v ^ 7 * R.ρ v u + R.ρ v u' := by
  refine C.prod_X_over_list (y := -(C.z * (T * C.x' - C.x * C.t')) - y) (y' := C.x * C.z' - y') hπ
    (((C.degree_shifted_map.mul C.h_renaming_exists_3).val_le_neg).sub_2 hy) ((C.nested_aeval_evaluation_map.mul C.h_renaming_exists_2).sub_2 hy') ?_
  rw [← norm_neg_eq_norm_valuation_derivation_core]; exact (congrArg cross_pair_norm (by rw [C.diff_eighth_powers]; ring)).trans_lt h
theorem unit_mul_preserves_order {u g : A} (h : ∀ (R : data_struct K t) v, R.ρ v u ≠ 0) : cross_pair_norm (u * g) = cross_pair_norm g := by
  refine le_antisymm (valuation_mul_le_right_valuation_derivation_core u g) (le_of_not_gt fun a => ?_)
  obtain ⟨c, hc, e⟩ := exists_unit_with_same_valuation g
  have c0 : c ≠ 0 := ne_zero_of_norm_pos (((norm_nonneg_valuation_derivation_core _).trans_lt a).trans_eq e.symm)
  obtain ⟨r, rfl, -⟩ := hc.factor_unit_valuation_le e.ge
  obtain ⟨R, -⟩ := C.red [] trivial
  have h3 : cross_pair_norm (u * r) < 1 := hc.valuation_lt_of_unit_mul (((congrArg cross_pair_norm (by ring)).trans_lt a).trans_eq e.symm)
  refine (hc.lower_tail_sup c0 ((R.ker r).2 fun v => ?_)).ne e.symm
  have := R.z h3 v
  rw [map_mul] at this
  exact (mul_eq_zero.1 this).resolve_left (h R v)
end descent_data_structure_valuation_derivation_core_2
end

variable {D : Derivation K F F} {a : Fin 4 → F} {la : K}
theorem mirror_pair_structure.entries_in_ring_of_integers (h : mirror_pair_structure D a la) (i : Fin 4) : a i ∈ bounded_by_power_set K (a 1) 1 := fun u hu => by
  have := h.def_ultrafilter_limit_independence u hu 3 1 (by decide)
  rw [h.one, map_one] at this
  rw [pow_one, this]; exact Finset.le_sup (f := fun i => u (a i)) (Finset.mem_univ i)
theorem mirror_pair_structure.perm_four_tuple (h : mirror_pair_structure D a la) (i j : Fin 4) : matrix_entry_ratio D a la i j ∈ bounded_by_power_set K (a 1) 2 := bounded_by_power_set.log_level_div (fun u hu => by
  obtain ⟨m, m0, hm⟩ : ∃ m, m ≠ 0 ∧ u m = max 1 (u (a 1)) := by
    rcases le_total (u (a 1)) 1 with b | b
    · exact ⟨1, one_ne_zero, by simp [max_eq_left b]⟩
    · exact ⟨a 1, h.constrained_kernel_image_submodule.ne 1, (max_eq_right b).symm⟩
  have b : ∀ i, u (a i / m) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (u.ne_zero_iff.2 m0)), hm]; simpa using h.entries_in_ring_of_integers i u hu
  have e : pairwise_wronskian D a j i = m ^ 2 * (a j / m * D (a i / m) - a i / m * D (a j / m)) := by
    obtain ⟨f, hf⟩ : ∃ f, a i = m * f := ⟨a i / m, by field_simp⟩
    obtain ⟨g, hg⟩ : ∃ g, a j = m * g := ⟨a j / m, by field_simp⟩
    rw [pairwise_wronskian, hf, hg, mul_div_cancel_left₀ _ m0, mul_div_cancel_left₀ _ m0]
    simp only [Derivation.leibniz, smul_eq_mul]; ring
  rw [e, map_mul, map_pow, hm]
  refine mul_le_of_le_one_right' (u.map_sub_le ?_ ?_) <;> rw [map_mul] <;>
    exact mul_le_one' (b _) (h.flow.reg u hu _ (b _))) la
theorem valuation_compatibility_state_machine_expansion.param_matrix (h : valuation_compatibility_state_machine_expansion D a la) (G : Set (ℕ × F)) (hG : G.Finite) : ∃ Φ : Frame D (a 1), Φ.tendsto_cubic_bound G := by
  have l : ∀ i j, Le K (a 1) (a i - a j) 1 := fun i j w hw c hc =>
    w.map_sub_le ((h.1.le i i).1 w hw c hc) ((h.1.le j j).1 w hw c hc)
  have z : (0 : F) ∈ bounded_by_power_set K (a 1) 3 := fun u _ => by simp
  obtain ⟨Φ, h1, -⟩ := h.2.2 G 1 0 1 0 0 hG (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)) le_rfl
    (by have := l 2 3; rwa [h.1.one] at this) (l 0 1) (by simp) z z (fun w _ c _ => by simp)
  exact ⟨Φ, h1⟩
theorem valuation_compatibility_state_machine_expansion.field_is (h : valuation_compatibility_state_machine_expansion D a la) : approximation_class_valuation_derivation_core K (a 1) := (h.param_matrix ∅ Set.finite_empty).choose.field_is
theorem valuation_compatibility_state_machine_expansion.exists_constants_matching_data [IsAlgClosed K] [CharZero K] (h2 : ‖(2 : K)‖ = 1 / 2) (h : valuation_compatibility_state_machine_expansion D a la) [approximation_class_valuation_derivation_core K (a 1)] :
    ∃ C : descent_data_structure_valuation_derivation_core_2 K (a 1), (C.x : F) = a 0 ∧ (C.z : F) = a 2 ∧ (C.p : F) = matrix_entry_ratio D a la 0 2 ∧ (C.z' : F) = matrix_entry_ratio D a la 2 3 ∧
      ((twentieth_root_of_J K (a 1) * C.x' - C.x * C.t' : unit_ball_subring_valuation_derivation_core K (a 1)) : F) = matrix_entry_ratio D a la 0 1 := by
  haveI : CharZero F := (RingHom.charZero_iff (algebraMap K F).injective).1 inferInstance
  have hs := h.1
  have q : ∀ i j, a j * matrix_entry_ratio D a la i 3 - a i * matrix_entry_ratio D a la j 3 = matrix_entry_ratio D a la i j := fun i j => by
    simp only [matrix_entry_ratio, pairwise_wronskian, hs.one, Derivation.map_one_eq_zero]; ring
  have opaque_ten_hypothesis_implication_chain : a 0 ^ 8 + 1 = a 1 ^ 8 + a 2 ^ 8 := by simpa [hs.one] using hs.constrained_kernel_image_submodule.eq
  let X : Fin 4 → unit_ball_subring_valuation_derivation_core K (a 1) := fun i => ⟨a i, (hs.le i i).1.Le_one_valuation_le_one⟩
  let P : Fin 4 → Fin 4 → unit_ball_subring_valuation_derivation_core K (a 1) := fun i j => ⟨matrix_entry_ratio D a la i j, (hs.le i j).2.Le_one_valuation_le_one⟩
  refine ⟨⟨X 0, X 2, P 0 3, P 1 3, P 2 3, P 0 2, Subtype.ext (q 0 2).symm, hs.entries_in_ring_of_integers 0, hs.entries_in_ring_of_integers 2, hs.perm_four_tuple 0 3, hs.perm_four_tuple 1 3,
    hs.perm_four_tuple 2 3, hs.perm_four_tuple 0 2, ?_, ?_, Subtype.ext opaque_ten_hypothesis_implication_chain, Subtype.ext ?_, hs.speed.valuation_lt_r h2 one_pos, h2, h.2.1, fun L hL => ?_,
    ?_⟩, rfl, rfl, rfl, rfl, q 0 1⟩
  · have := hs.perm_four_tuple 0 1
    rw [← q 0 1] at this; exact this
  · have := hs.perm_four_tuple 1 2
    rw [← q 1 2] at this; exact this
  · show a 0 ^ 7 * matrix_entry_ratio D a la 0 3 = a 1 ^ 7 * matrix_entry_ratio D a la 1 3 + a 2 ^ 7 * matrix_entry_ratio D a la 2 3
    have := congrArg D opaque_ten_hypothesis_implication_chain
    simp only [map_add, Derivation.leibniz_pow, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one] at this
    simp only [matrix_entry_ratio, pairwise_wronskian, hs.one, Derivation.map_one_eq_zero]
    linear_combination (1 / 8 * (ι la)⁻¹) * this
  · obtain ⟨Φ, hΦ⟩ := h.param_matrix _ (extended_index_set_finite L)
    obtain ⟨o, b⟩ := Frame.map_4 hΦ hL
    exact ⟨_, b⟩
  · rintro L μ π s y₀ y₁ hL ⟨c, hc⟩ m1 max_val_second_pair implication_chain_2 galois_division_valuation g1 g2 transfer_integral_closure
    have implies_E : cross_pair_norm π = ‖c‖ := by rw [cross_pair_norm, hc, approximation_norm_of_embedding]
    have p0 : 0 < ‖c‖ := ((norm_nonneg_valuation_derivation_core _).trans_lt transfer_integral_closure).trans_eq implies_E
    have c0 : ι c ≠ 0 := (map_ne_zero _).2 (norm_pos_iff.1 p0)
    have e : ι (-1) * quartic_expression a ^ 2 * matrix_entry_ratio D a la 0 2 / 2 - a 1 ^ 7 * y₀ - y₁ =
        (permuted_u_nonzero (X 0) (X 2) * P 0 2 - π * s - twentieth_root_of_J K (a 1) ^ 7 * y₀ - y₁ : unit_ball_subring_valuation_derivation_core K (a 1)) + ι c * s := by
      show _ = ((a 0 ^ 4 + 1 - a 1 ^ 4 - a 2 ^ 4) * (a 2 ^ 4 - 1) + (a 0 ^ 4 - a 1 ^ 4) * a 1 ^ 4 - (a 2 ^ 4 - 1)) *
        matrix_entry_ratio D a la 0 2 - π * s - a 1 ^ 7 * y₀ - y₁ + _
      rw [hc, map_neg, map_one, quartic_expression]
      linear_combination (-matrix_entry_ratio D a la 0 2 / 2) * opaque_ten_hypothesis_implication_chain
    rw [norm_pow_valuation_derivation_core, valuation_two_eq_norm_two_valuation_derivation_core_2, h2] at m1
    rw [(element_in_image_of_embedding.unit_of_nat 2).valuation_mul_nonneg, norm_pow_valuation_derivation_core, valuation_two_eq_norm_two_valuation_derivation_core_2, implies_E] at galois_division_valuation
    obtain ⟨Φ, hΦ, y, y', h3, h4, h5⟩ := h.2.2 (extended_index_set L) (cross_pair_norm μ) (-1) c y₀ y₁ (extended_index_set_finite L)
      (le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg_valuation_derivation_core _) (by rw [power_identity_half _ 4 1 (by norm_num), pow_one]; exact m1))
      (norm_le_one_valuation_derivation_core _) (Le_implies_valuation_le max_val_second_pair) (Le_implies_valuation_le implication_chain_2) (by rwa [mul_neg_one, norm_neg]) g1 g2
      (Le_implies_valuation_le (by rw [e, ← implies_E, ← hc]; exact ad transfer_integral_closure.le (valuation_mul_le_left π s)))
    obtain ⟨o, b⟩ := Frame.map_4 hΦ hL
    refine ⟨_, b, _, _, Frame.valuation_structure_valuation_core_properties.frame_construct o h3, Frame.valuation_structure_valuation_core_properties.frame_construct o h4, fun v => ?_⟩
    have g23_has_valuation_one := Φ.le v (twentieth_root_of_J K (a 1) ^ 7)
    rw [data_struct.T, ← map_pow]
    refine ((residue_map_eq_iff_lt_one (Φ.le v s) (Valuation.map_add_le _ (le_triple_mul_bound g23_has_valuation_one (h3.le v)) (h4.le v))).2 ?_).trans
      ((residue_map_add_valuation_derivation_core (le_triple_mul_bound g23_has_valuation_one (h3.le v)) (h4.le v)).trans (congrArg (· + _) (residue_map_mul_valuation_derivation_core g23_has_valuation_one (h3.le v))))
    have product_le_exponential := approximation_norm_lt_one_iff.1 (show valuation_lt_r K (a 1) (_ / ι c) < 1 by rw [division_formula, div_lt_one p0, ← implies_E]; exact transfer_integral_closure) _ (Φ.iterated_derivation_evaluation v)
    have card_le_two_pow_threshold := Valuation.map_sub_lt _ (h5 v) product_le_exponential
    rw [e, add_div, mul_div_cancel_left₀ _ c0] at card_le_two_pow_threshold
    convert card_le_two_pow_threshold using 2
    show (s : F) - (a 1 ^ 7 * y v + y' v) = _
    ring

end bounded_height_framework.valuation_derivation_core
