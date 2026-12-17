import Proofs.schanuel_main_implications

noncomputable section

namespace bounded_height_framework.schanuel_main

open bounded_height_framework.height_valuation_transfer

namespace main_theorem_33

open bounded_height_framework.V.extended_scheme_height_properties

section delta_function_structure

variable {F : Type} [Field F]

theorem matrix_det_column_replacement {q : ℕ} (M N : Matrix (Fin (q + 1)) (Fin (q + 1)) F) (s : F)
    (t : Fin q → F) (h0 : ∀ r, N r 0 = s * M r 0 + ∑ k : Fin q, t k * M r k.succ)
    (hs : ∀ r (k : Fin q), N r k.succ = M r k.succ) : N.det = s * M.det := by
  let B : Matrix (Fin (q + 1)) (Fin (q + 1)) F := Matrix.of fun j l =>
    Fin.cases ((Fin.cons s t : Fin (q + 1) → F) j) (fun k : Fin q => if j = k.succ then 1 else 0) l
  have hN : N = M * B := by
    ext r l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [h0, Matrix.mul_apply, Fin.sum_univ_succ]
      simp [B, mul_comm]
    · rw [hs, Matrix.mul_apply]
      simp [B]
  have hB : B.det = s := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h1 : B.submatrix Fin.succ Fin.succ = 1 := by
      ext j k
      simp [B, Matrix.one_apply]
    have h2 : ∀ x : Fin q, B 0 x.succ = 0 := fun x => by
      simp [B, Ne.symm (Fin.succ_ne_zero x)]
    have h3 : B 0 0 = s := by simp [B]
    have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
    simp only [e, h1, h2, h3, Matrix.det_one, mul_zero, zero_mul,
      Finset.sum_const_zero, add_zero, pow_zero, one_mul, mul_one, Fin.val_zero]
  rw [hN, Matrix.det_mul, hB, mul_comm]

variable {L : Type} [Field L] [Algebra L F]

theorem derivation_prod_rule (δ : Derivation L F F) {q : ℕ} (v : Fin q → F) (frame_derivative_formula : ∀ k, v k ≠ 0) :
    δ (∏ k, v k) = (∏ k, v k) * ∑ k, δ (v k) / v k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, Derivation.leibniz, ih _ (fun k => frame_derivative_formula _)]
    simp only [smul_eq_mul]
    field_simp [frame_derivative_formula 0]
    ring

theorem derivation_wronskian_scaling_residue_map_and_valuation_subring {q : ℕ} (D : Fin (q + 1) → Derivation L F F) (g : F) (v : Fin q → F)
    (frame_derivative_formula : ∀ k, v k ≠ 0) :
    reindexed_matrix_det D (Fin.cons (g / ∏ k, v k) v) = reindexed_matrix_det D (Fin.cons g v) / ∏ k, v k := by
  have hP : ∏ k, v k ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => frame_derivative_formula k
  unfold reindexed_matrix_det
  refine Eq.trans (matrix_det_column_replacement _ _ (∏ k, v k)⁻¹ (fun k => -(g / ∏ k, v k) / v k) ?_ ?_)
    (inv_mul_eq_div _ _)
  · intro r
    simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ]
    rw [Derivation.leibniz_div, derivation_prod_rule _ v frame_derivative_formula]
    have hs : ∑ k, -(g / ∏ k, v k) / v k * D r (v k) =
        -(g / ∏ k, v k) * ∑ k, D r (v k) / v k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hs]
    simp only [smul_eq_mul]
    field_simp
    ring
  · intro r k
    simp

theorem cons_first_deriv_alt {q : ℕ} (E : Fin (q + 1) → Derivation L F F) (π : F) (u : Fin q → F)
    (h0 : E 0 π = 1) (hs : ∀ r : Fin q, E r.succ π = 0) :
    reindexed_matrix_det E (Fin.cons π u) = reindexed_matrix_det (fun r : Fin q => E r.succ) u := by
  unfold reindexed_matrix_det
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, h0, hs, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, pow_zero, one_mul, Fin.val_zero]
  have e : (Fin.succAbove 0 : Fin q → Fin (q + 1)) = Fin.succ := funext Fin.zero_succAbove
  rw [e]
  rfl

theorem cons_second_deriv_alt {q : ℕ} (E : Fin (q + 2) → Derivation L F F) (g π : F)
    (u : Fin q → F) (i : Fin (q + 2)) (hπ : ∀ a, E a π = if a = i then 1 else 0) :
    reindexed_matrix_det E (Fin.cons g (Fin.cons π u)) =
      (-1) ^ ((i : ℕ) + 1) * reindexed_matrix_det (fun a : Fin (q + 1) => E (i.succAbove a)) (Fin.cons g u) := by
  unfold reindexed_matrix_det
  rw [Matrix.det_succ_column _ (0 : Fin (q + 1)).succ]
  rw [Finset.sum_eq_single i]
  · simp only [Matrix.of_apply, Fin.cons_succ, Fin.cons_zero, hπ, ite_true, mul_one,
      Fin.val_succ, Fin.val_zero, zero_add]
    congr 1
    congr 1
    ext a k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp
    · simp
  · intro b _ hb
    simp [hπ, hb]
  · simp

end delta_function_structure


section set_indicator_representation

variable {K κ : Type} [Field K] [Field κ] (O : ValuationSubring K) (φ : O →+* κ)

open Classical in
def ev (x : K) : κ := if h : x ∈ O then φ ⟨x, h⟩ else 0

theorem residue_map_coe (x : K) (h : x ∈ O) : ev O φ x = φ ⟨x, h⟩ := by
  simp [ev, h]

theorem residue_map_subtype (w : O) : ev O φ w = φ w := residue_map_coe O φ _ w.2

theorem ae_indicator_one_eq_one : ev O φ 1 = 1 := by
  rw [residue_map_coe O φ 1 O.one_mem]
  exact map_one φ

theorem ev_add_tree_pullback_submodule {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x + y) = ev O φ x + ev O φ y := by
  rw [residue_map_coe O φ _ hx, residue_map_coe O φ _ hy, residue_map_coe O φ _ (add_mem hx hy), ← map_add]
  rfl

theorem val_X_multiplicative {x y : K} (hx : x ∈ O) (hy : y ∈ O) : ev O φ (x * y) = ev O φ x * ev O φ y := by
  rw [residue_map_coe O φ _ hx, residue_map_coe O φ _ hy, residue_map_coe O φ _ (mul_mem hx hy), ← map_mul]
  rfl

theorem residue_map_neg {x : K} (hx : x ∈ O) : ev O φ (-x) = -ev O φ x := by
  rw [residue_map_coe O φ _ hx, residue_map_coe O φ _ (neg_mem hx), ← map_neg]
  rfl

theorem residue_map_finsum {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∑ a, f a ∈ O ∧ ev O φ (∑ a, f a) = ∑ a, ev O φ (f a) := by
  have e : (∑ a, f a) = Subtype.val (∑ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∑ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, residue_map_subtype, map_sum]
  exact Finset.sum_congr rfl fun a _ => (residue_map_coe O φ _ (h a)).symm

theorem ev_finset_prod {ι : Type} [Fintype ι] (f : ι → K) (h : ∀ a, f a ∈ O) :
    ∏ a, f a ∈ O ∧ ev O φ (∏ a, f a) = ∏ a, ev O φ (f a) := by
  have e : (∏ a, f a) = Subtype.val (∏ a, (⟨f a, h a⟩ : O)) := by simp
  refine ⟨by rw [e]; exact (∏ a, (⟨f a, h a⟩ : O)).2, ?_⟩
  rw [e, residue_map_subtype, map_prod]
  exact Finset.prod_congr rfl fun a _ => (residue_map_coe O φ _ (h a)).symm

theorem residue_map_det {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (h : ∀ r j, M r j ∈ O) :
    M.det ∈ O ∧ ev O φ M.det = (Matrix.of fun r j => ev O φ (M r j)).det := by
  let monomial_order_type : Matrix (Fin n) (Fin n) O := Matrix.of fun r j => ⟨M r j, h r j⟩
  have e : M.det = Subtype.val monomial_order_type.det := by
    rw [show Subtype.val monomial_order_type.det = O.toSubring.subtype monomial_order_type.det from rfl, RingHom.map_det]
    rfl
  refine ⟨by rw [e]; exact monomial_order_type.det.2, ?_⟩
  rw [e, residue_map_subtype, RingHom.map_det]
  congr 1
  ext r j
  simp [monomial_order_type, residue_map_coe O φ _ (h r j)]

variable {O φ}

theorem residue_map_unit_div (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x u : K} (hx : x ∈ O)
    (hu : O.valuation u = 1) :
    u ∈ O ∧ ev O φ u ≠ 0 ∧ x / u ∈ O ∧ ev O φ (x / u) = ev O φ x / ev O φ u := by
  have h_u_good : u ∈ O := (O.valuation_le_one_iff u).1 hu.le
  have kernel_nonzero : ev O φ u ≠ 0 := by
    rw [residue_map_coe O φ _ h_u_good]
    intro h0
    have := (hφ _).1 h0
    simp [hu] at this
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hxu : x / u ∈ O := (O.valuation_le_one_iff _).1 (by
    rw [map_div₀, hu, div_one]
    exact (O.valuation_le_one_iff x).2 hx)
  refine ⟨h_u_good, kernel_nonzero, hxu, eq_div_of_mul_eq kernel_nonzero ?_⟩
  rw [← val_X_multiplicative O φ hxu h_u_good, div_mul_cancel₀ x hu0]

theorem residue_map_eq_zero_iff (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) {x : K} (hx : x ∈ O) :
    ev O φ x = 0 ↔ O.valuation x < 1 := by
  rw [residue_map_coe O φ _ hx]
  exact hφ _

variable (O φ)

def comp (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ) :
    ValuationSubring K where
  carrier := {x | x ∈ O ∧ ev O φ x ∈ V}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨mul_mem ha hb, by rw [val_X_multiplicative O φ ha hb]; exact mul_mem ha' hb'⟩
  one_mem' := ⟨O.one_mem, by rw [ae_indicator_one_eq_one]; exact V.one_mem⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, by rw [ev_add_tree_pullback_submodule O φ ha hb]; exact add_mem ha' hb'⟩
  zero_mem' := ⟨O.zero_mem, by rw [residue_map_coe O φ 0 O.zero_mem]; exact (map_zero φ) ▸ V.zero_mem⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨neg_mem ha, by rw [residue_map_neg O φ ha]; exact neg_mem ha'⟩
  mem_or_inv_mem' := by
    intro x
    by_cases hx : x ∈ O
    · by_cases h0 : ev O φ x = 0
      · left
        exact ⟨hx, h0 ▸ V.zero_mem⟩
      · have frame_derivative_formula : O.valuation x = 1 := by
          have h1 := (O.valuation_le_one_iff x).2 hx
          have h2 : ¬ O.valuation x < 1 := fun h => h0 ((residue_map_eq_zero_iff hφ hx).2 h)
          exact le_antisymm h1 (not_lt.1 h2)
        have hx0 : x ≠ 0 := by
          rintro rfl
          simp at frame_derivative_formula
        have hinv : O.valuation x⁻¹ = 1 := by rw [map_inv₀, frame_derivative_formula, inv_one]
        have inv_in_set_2 : x⁻¹ ∈ O := (O.valuation_le_one_iff _).1 hinv.le
        have he : ev O φ x⁻¹ = (ev O φ x)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← val_X_multiplicative O φ inv_in_set_2 hx, inv_mul_cancel₀ hx0, ae_indicator_one_eq_one]
        rcases V.mem_or_inv_mem (ev O φ x) with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨inv_in_set_2, he ▸ h⟩
    · right
      have inv_in_set_2 : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left hx
      refine ⟨inv_in_set_2, ?_⟩
      have hlt : O.valuation x⁻¹ < 1 := by
        by_contra hc
        have h1 := (O.valuation_le_one_iff _).2 inv_in_set_2
        have h2 : O.valuation x⁻¹ = 1 := le_antisymm h1 (not_lt.1 hc)
        apply hx
        rw [← O.valuation_le_one_iff, ← inv_inv x, map_inv₀, h2, inv_one]
      rw [(residue_map_eq_zero_iff hφ inv_in_set_2).2 hlt]
      exact V.zero_mem

theorem comp_domain_mem_iff (hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1) (V : ValuationSubring κ)
    (x : K) : x ∈ comp O φ hφ V ↔ x ∈ O ∧ ev O φ x ∈ V := Iff.rfl

end set_indicator_representation

section Append

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem append_additivity_of_residue_map_and_valuation_subring_2 {p s s' : ℕ} (c : Fin s → K) (y : Fin s → Fin p → K) (c' : Fin s' → K)
    (y' : Fin s' → Fin p → K) :
    submodule_2 L (Fin.append c c') (Fin.append y y') = submodule_2 L c y + submodule_2 L c' y' := by
  simp [submodule_2, Fin.sum_univ_add]

theorem append_split_sum {p s s' : ℕ} (Δ : Fin p → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    ∑ a, Fin.append c c' a * reindexed_matrix_det Δ (Fin.append y y' a) =
      ∑ a, c a * reindexed_matrix_det Δ (y a) + ∑ a, c' a * reindexed_matrix_det Δ (y' a) := by
  simp [Fin.sum_univ_add]

theorem append_additivity_of_residue_map_and_valuation_subring_3 {p s s' : ℕ} (D : Fin (p + 1) → Derivation L K K) (c : Fin s → K)
    (y : Fin s → Fin p → K) (c' : Fin s' → K) (y' : Fin s' → Fin p → K) :
    evaluated_atom D (Fin.append c c') (Fin.append y y') = evaluated_atom D c y + evaluated_atom D c' y' := by
  simp [evaluated_atom, Fin.sum_univ_add]

end Append

section valuation_matrix_data

variable {K κ : Type} [Field K] [Field κ] {p : ℕ}

theorem unit_valuation_one_in_H {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ∈ O :=
  (O.valuation_le_one_iff u).1 h.le

theorem valuation_eq_one_implies_ne_zero {O : ValuationSubring K} {u : K} (h : O.valuation u = 1) : u ≠ 0 := by
  rintro rfl
  simp at h

theorem valuation_prod_eq_one {O : ValuationSubring K} {s : ℕ} (u : Fin s → K)
    (h : ∀ k, O.valuation (u k) = 1) : O.valuation (∏ k, u k) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun k _ => h k

theorem cons_mem_valuation_subring {O : ValuationSubring K} {q : ℕ} {g : K} {u : Fin q → K} (hg : g ∈ O)
    (hu : ∀ k, u k ∈ O) : ∀ k, (Fin.cons g u : Fin (q + 1) → K) k ∈ O := fun k => by
  refine Fin.cases ?_ (fun k => ?_) k <;> simp [hg, hu]

variable [Algebra ℂ K] [Algebra ℂ κ]

structure ramification_data_hahn_series_order_ramification (O : ValuationSubring K) (φ : O →+* κ) (D : Fin (p + 2) → Derivation ℂ K K)
    (D' : Fin (p + 1) → Derivation ℂ κ κ) (π : K) (i : Fin (p + 2)) : Prop where
  hφ : ∀ w, φ w = 0 ↔ O.valuation (w : K) < 1
  hπ : ∀ a, D a π = if a = i then 1 else 0
  pi_ne_zero_2 : π ≠ 0
  pi_in_ring : π ∈ O
  h_val_lt_one : O.valuation π < 1
  closed_under_d : ∀ a, ∀ w ∈ O, D a w ∈ O
  hD' : ∀ a w, w ∈ O → D' a (ev O φ w) = ev O φ (D (i.succAbove a) w)

variable {O : ValuationSubring K} {φ : O →+* κ} {D : Fin (p + 2) → Derivation ℂ K K}
  {D' : Fin (p + 1) → Derivation ℂ κ κ} {π : K} {i : Fin (p + 2)}

theorem mem_valuation_subring {q : ℕ} (E : Fin q → Derivation ℂ K K) (hE : ∀ a, ∀ w ∈ O, E a w ∈ O)
    (u : Fin q → K) (hu : ∀ k, u k ∈ O) : reindexed_matrix_det E u ∈ O := by
  let monomial_order_type : Matrix (Fin q) (Fin q) O := Matrix.of fun r k => ⟨E r (u k), hE _ _ (hu k)⟩
  have e : reindexed_matrix_det E u = Subtype.val monomial_order_type.det := by
    unfold reindexed_matrix_det
    rw [show Subtype.val monomial_order_type.det = O.toSubring.subtype monomial_order_type.det from rfl, RingHom.map_det]
    rfl
  rw [e]
  exact monomial_order_type.det.2

theorem ev_commutes_with (S : ramification_data_hahn_series_order_ramification O φ D D' π i) {q : ℕ} (E : Fin q → Fin (p + 1)) (u : Fin q → K)
    (hu : ∀ k, u k ∈ O) :
    ev O φ (reindexed_matrix_det (fun r => D (i.succAbove (E r))) u) =
      reindexed_matrix_det (fun r => D' (E r)) (fun k => ev O φ (u k)) := by
  have h2 := (residue_map_det O φ (Matrix.of fun r k => D (i.succAbove (E r)) (u k))
    fun r k => S.closed_under_d _ _ (hu k)).2
  unfold reindexed_matrix_det
  rw [h2]
  congr 1
  ext r k
  simp [S.hD' _ _ (hu k)]

theorem ev_pi_sum_formula (S : ramification_data_hahn_series_order_ramification O φ D D' π i) (h_intro_90 : wedge_well_defined_property) {t s s' : ℕ} (c : Fin t → K)
    (y : Fin t → Fin (p + 1) → K) (g : Fin s → K) (u : Fin s → Fin p → K) (g' : Fin s' → K)
    (u' : Fin s' → Fin (p + 1) → K) (hg : ∀ a, g a ∈ O ∧ ∀ k, O.valuation (u a k) = 1)
    (hg' : ∀ a, g' a ∈ O ∧ ∀ k, O.valuation (u' a k) = 1)
    (hω : submodule_2 ℂ c y = submodule_2 ℂ (fun a => g a / (π * ∏ k, u a k)) (fun a => Fin.cons π (u a)) +
      submodule_2 ℂ (fun a => g' a / ∏ k, u' a k) u') (J : Fin p → Fin (p + 1)) :
    ev O φ (π * ∑ a, c a * reindexed_matrix_det (fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r)) (y a)) =
      ∑ a, ev O φ (g a) / (∏ k, ev O φ (u a k)) * reindexed_matrix_det (fun r => D' (J r))
        (fun k => ev O φ (u a k)) := by
  set Δ : Fin (p + 1) → Derivation ℂ K K := fun r => D ((Fin.cons i (fun r => i.succAbove (J r)) :
        Fin (p + 1) → Fin (p + 2)) r) with hΔ
  have happ := hω.trans (append_additivity_of_residue_map_and_valuation_subring_2 _ _ _ _).symm
  have complex_sign_to_zmod2 := ((h_intro_90 ℂ K (p + 1)).2 _ _ c y _ _).1 happ Δ
  rw [complex_sign_to_zmod2, append_split_sum, mul_add, Finset.mul_sum, Finset.mul_sum]
  have hα : ∀ a, π * (g a / (π * ∏ k, u a k) * reindexed_matrix_det Δ (Fin.cons π (u a))) =
      g a / (∏ k, u a k) * reindexed_matrix_det (fun r => D (i.succAbove (J r))) (u a) := by
    intro a
    rw [cons_first_deriv_alt Δ π (u a) (by simp [hΔ, S.hπ])
      (fun r => by simp [hΔ, S.hπ, Fin.succAbove_ne])]
    rw [← mul_assoc, mul_div_assoc', mul_div_mul_left _ _ S.pi_ne_zero_2]
    rfl
  simp only [hα]
  have h_u_good : ∀ a k, u a k ∈ O := fun a k => unit_valuation_one_in_H ((hg a).2 k)
  have h_unit_val_in_o : ∀ a k, u' a k ∈ O := fun a k => unit_valuation_one_in_H ((hg' a).2 k)
  have hA : ∀ a, g a / (∏ k, u a k) ∈ O ∧ ev O φ (g a / (∏ k, u a k)) =
      ev O φ (g a) / ∏ k, ev O φ (u a k) := by
    intro a
    obtain ⟨-, -, h1, h2⟩ := residue_map_unit_div S.hφ (hg a).1 (valuation_prod_eq_one _ (hg a).2)
    exact ⟨h1, by rw [h2, (ev_finset_prod O φ _ (h_u_good a)).2]⟩
  have house_bound_2 : ∀ a, reindexed_matrix_det (fun r => D (i.succAbove (J r))) (u a) ∈ O := fun a =>
    mem_valuation_subring _ (fun r => S.closed_under_d _) _ (h_u_good a)
  have hB : ∀ b, g' b / ∏ k, u' b k ∈ O := fun b =>
    (residue_map_unit_div S.hφ (hg' b).1 (valuation_prod_eq_one _ (hg' b).2)).2.2.1
  have h_free_lattice_eval : ∀ b, reindexed_matrix_det Δ (u' b) ∈ O := fun b => mem_valuation_subring _ (fun r => S.closed_under_d _) _ (h_unit_val_in_o b)
  have hβ : ∀ b, π * ((g' b / ∏ k, u' b k) * reindexed_matrix_det Δ (u' b)) ∈ O ∧
      ev O φ (π * ((g' b / ∏ k, u' b k) * reindexed_matrix_det Δ (u' b))) = 0 := by
    intro b
    have h1 := mul_mem (hB b) (h_free_lattice_eval b)
    refine ⟨mul_mem S.pi_in_ring h1, ?_⟩
    rw [val_X_multiplicative O φ S.pi_in_ring h1, (residue_map_eq_zero_iff S.hφ S.pi_in_ring).2 S.h_val_lt_one, zero_mul]
  have h_alpha_snd : ∀ a, g a / (∏ k, u a k) * reindexed_matrix_det (fun r => D (i.succAbove (J r))) (u a) ∈ O :=
    fun a => mul_mem (hA a).1 (house_bound_2 a)
  rw [ev_add_tree_pullback_submodule O φ (residue_map_finsum O φ _ h_alpha_snd).1 (residue_map_finsum O φ _ fun b => (hβ b).1).1, (residue_map_finsum O φ _ h_alpha_snd).2,
    (residue_map_finsum O φ _ fun b => (hβ b).1).2]
  simp only [fun b => (hβ b).2, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [val_X_multiplicative O φ (hA a).1 (house_bound_2 a), (hA a).2, ev_commutes_with S J (u a) (h_u_good a)]

end valuation_matrix_data

end main_theorem_33

theorem main_theorem_33 : configuration_from_hypotheses := by
  intro h_extra_83 h_intro_90 field_param h_wedge_trace h_intro_var h_intro_121 K _ _ X p t O D z c y i poly_span_vanishing pred_trace h_product_bound_6 hD h_xj_in_o closed_under_d
    hu nonvanishing_log_representation
  obtain ⟨h_param_scheme, pi_ne_zero_3, pi_ne_zero_2⟩ := h_extra_83 ℂ K X O h_product_bound_6
  have h_val_lt_one : O.valuation (z i) < 1 := (hu.2 (z i)).2 le_rfl
  have hdisc : uniformizer_with_discrete_value_group O (z i) := by
    refine ⟨hu, fun a ha => ?_⟩
    obtain ⟨j, hj⟩ := pi_ne_zero_2.2 a ha
    have h1 : O.valuation pi_ne_zero_3 < 1 := (pi_ne_zero_2.1.2 pi_ne_zero_3).2 le_rfl
    have e : O.valuation pi_ne_zero_3 = O.valuation (z i) :=
      le_antisymm ((hu.2 pi_ne_zero_3).1 h1) ((pi_ne_zero_2.1.2 (z i)).1 h_val_lt_one)
    exact ⟨j, by rw [hj, e]⟩
  obtain ⟨κ, _, _, φ, D', -, hφ, phi_eq_f_2, h_intro_g, h_bound_28, pm_map_witness, hD'⟩ :=
    h_intro_121 ℂ K X (p + 1) O D (fun l => ⟨z l, h_xj_in_o l⟩) i closed_under_d pred_trace h_product_bound_6 hD hu
  have S : main_theorem_33.ramification_data_hahn_series_order_ramification O φ D D' (z i) i :=
    { hφ := hφ
      hπ := fun a => hD.1 a i
      pi_ne_zero_2 := hu.1
      pi_in_ring := h_xj_in_o i
      h_val_lt_one := h_val_lt_one
      closed_under_d := closed_under_d
      hD' := fun a w hw => by
        rw [main_theorem_33.residue_map_coe O φ _ hw, main_theorem_33.residue_map_coe O φ _ (closed_under_d _ _ hw)]
        exact hD' a ⟨w, hw⟩ }
  obtain ⟨s1, s1', g1, u1, modular_existence_of_good_triple, cone_u_mem, hg1, inv_g_succ_le_one, omega_bound⟩ :=
    h_intro_var ℂ K p O O (z i) (submodule_2 ℂ c y) hdisc (nonvanishing_log_representation O h_param_scheme)
  have h_u_good : ∀ a k, u1 a k ∈ O := fun a k => main_theorem_33.unit_valuation_one_in_H ((hg1 a).2 k)
  have h_log_card_le : has_bounded_lift (submodule_2 ℂ (fun a => main_theorem_33.ev O φ (g1 a) /
      ∏ k, main_theorem_33.ev O φ (u1 a k)) (fun a k => main_theorem_33.ev O φ (u1 a k))) := by
    intro V hV
    have cone_element_from_finset : ∀ a : ℂ, algebraMap ℂ K a ∈ main_theorem_33.comp O φ hφ V := fun a =>
      ⟨h_param_scheme a, by rw [main_theorem_33.residue_map_coe O φ _ (h_param_scheme a), phi_eq_f_2]; exact hV a⟩
    obtain ⟨s2, s2', g2, primrec_snd_unpair, h_mul_le_mul_19, h_snd_unpair, hg2, h_snd_unpair_2, omega2_eq⟩ :=
      h_intro_var ℂ K p O (main_theorem_33.comp O φ hφ V) (z i) (submodule_2 ℂ c y) hdisc
        (nonvanishing_log_representation _ cone_element_from_finset)
    have valuation_one_x : ∀ a, g2 a ∈ O ∧ ∀ k, O.valuation (primrec_snd_unpair a k) = 1 := fun a =>
      ⟨((main_theorem_33.comp_domain_mem_iff O φ hφ V _).1 (hg2 a).1).1, (hg2 a).2⟩
    have h_valuation_unit : ∀ a, h_mul_le_mul_19 a ∈ O ∧ ∀ k, O.valuation (h_snd_unpair a k) = 1 := fun a =>
      ⟨((main_theorem_33.comp_domain_mem_iff O φ hφ V _).1 (h_snd_unpair_2 a).1).1, (h_snd_unpair_2 a).2⟩
    have heq : submodule_2 ℂ (fun a => main_theorem_33.ev O φ (g1 a) /
        ∏ k, main_theorem_33.ev O φ (u1 a k)) (fun a k => main_theorem_33.ev O φ (u1 a k)) =
        submodule_2 ℂ (fun a => main_theorem_33.ev O φ (g2 a) / ∏ k, main_theorem_33.ev O φ (primrec_snd_unpair a k))
          (fun a k => main_theorem_33.ev O φ (primrec_snd_unpair a k)) := by
      refine ((h_intro_90 ℂ κ p).2 s1 s2 _ _ _ _).2 (p + 1) D'
        (fun a => φ ⟨z (i.succAbove a), h_xj_in_o _⟩) pm_map_witness (fun J _ => ?_)
      exact (main_theorem_33.ev_pi_sum_formula S h_intro_90 c y g1 u1 modular_existence_of_good_triple cone_u_mem hg1 inv_g_succ_le_one omega_bound J).symm.trans
        (main_theorem_33.ev_pi_sum_formula S h_intro_90 c y g2 primrec_snd_unpair h_mul_le_mul_19 h_snd_unpair valuation_one_x h_valuation_unit omega2_eq J)
    rw [heq]
    exact ⟨s2, fun a => main_theorem_33.ev O φ (g2 a), fun a k => main_theorem_33.ev O φ (primrec_snd_unpair a k),
      fun a => ((main_theorem_33.comp_domain_mem_iff O φ hφ V _).1 (hg2 a).1).2, rfl⟩
  have h_transfer_5 := poly_span_vanishing κ s1 _ _ D' (fun a => φ ⟨z (i.succAbove a), h_xj_in_o _⟩) h_intro_g h_bound_28 h_log_card_le
    pm_map_witness
  have happ := omega_bound.trans (main_theorem_33.append_additivity_of_residue_map_and_valuation_subring_2 _ _ _ _).symm
  have hsrc : evaluated_atom D c y = evaluated_atom D (Fin.append (fun a => g1 a / (z i * ∏ k, u1 a k))
      (fun a => modular_existence_of_good_triple a / ∏ k, cone_u_mem a k)) (Fin.append (fun a => Fin.cons (z i) (u1 a)) cone_u_mem) := by
    rw [← h_wedge_trace ℂ K (p + 1) t D z c y hD, ← h_wedge_trace ℂ K (p + 1) _ D z _ _ hD]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [(field_param ℂ K (p + 1) t D c y (z l)).1 _ _ _ happ]
  rw [hsrc, main_theorem_33.append_additivity_of_residue_map_and_valuation_subring_3]
  refine add_mem ?_ ?_
  · show ∑ a, reindexed_matrix_det D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) ∈ O
    have log_height_bound : ∀ a, reindexed_matrix_det D (Fin.cons (g1 a / (z i * ∏ k, u1 a k)) (Fin.cons (z i) (u1 a))) =
        (-1) ^ ((i : ℕ) + 1) * (reindexed_matrix_det (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k) / z i) := by
      intro a
      have frame_derivative_formula : ∀ k, (Fin.cons (z i) (u1 a) : Fin (p + 1) → K) k ≠ 0 := fun k => by
        refine Fin.cases ?_ (fun k => ?_) k
        · simpa using hu.1
        · simpa using main_theorem_33.valuation_eq_one_implies_ne_zero ((hg1 a).2 k)
      have h := main_theorem_33.derivation_wronskian_scaling_residue_map_and_valuation_subring D (g1 a) _ frame_derivative_formula
      rw [Fin.prod_cons] at h
      rw [h, main_theorem_33.cons_second_deriv_alt D (g1 a) (z i) (u1 a) i (fun b => hD.1 b i)]
      ring
    simp only [log_height_bound]
    rw [← Finset.mul_sum, ← Finset.sum_div]
    refine mul_mem (pow_mem (neg_mem O.one_mem) _) ?_
    have hcons : ∀ a k, (Fin.cons (g1 a) (u1 a) : Fin (p + 1) → K) k ∈ O :=
      fun a => main_theorem_33.cons_mem_valuation_subring (hg1 a).1 (h_u_good a)
    have h_degree_bound_11 : ∀ a, reindexed_matrix_det (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
        (∏ k, u1 a k) ∈ O ∧
        main_theorem_33.ev O φ (reindexed_matrix_det (fun r => D (i.succAbove r)) (Fin.cons (g1 a) (u1 a)) /
          (∏ k, u1 a k)) =
        reindexed_matrix_det D' (Fin.cons (main_theorem_33.ev O φ (g1 a)) fun k => main_theorem_33.ev O φ (u1 a k)) /
          ∏ k, main_theorem_33.ev O φ (u1 a k) := by
      intro a
      obtain ⟨-, -, h1, h2⟩ := main_theorem_33.residue_map_unit_div hφ
        (main_theorem_33.mem_valuation_subring _ (fun r => closed_under_d _) _ (hcons a))
        (main_theorem_33.valuation_prod_eq_one _ (hg1 a).2)
      refine ⟨h1, ?_⟩
      have h3 := main_theorem_33.ev_commutes_with S (fun r => r) _ (hcons a)
      beta_reduce at h3
      rw [h2, h3, (main_theorem_33.ev_finset_prod O φ _ (h_u_good a)).2]
      congr 2
      funext k
      refine Fin.cases ?_ (fun k => ?_) k <;> simp
    have hsum := main_theorem_33.residue_map_finsum O φ _ fun a => (h_degree_bound_11 a).1
    have house_zero_eq_zero_house_function_and_theta_polynomials : main_theorem_33.ev O φ (∑ a, reindexed_matrix_det (fun r => D (i.succAbove r))
        (Fin.cons (g1 a) (u1 a)) / (∏ k, u1 a k)) = 0 := by
      rw [hsum.2, ← h_transfer_5]
      unfold evaluated_atom
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [(h_degree_bound_11 a).2]
      have kernel_nonzero : ∀ k, main_theorem_33.ev O φ (u1 a k) ≠ 0 := fun k =>
        (main_theorem_33.residue_map_unit_div hφ O.one_mem ((hg1 a).2 k)).2.1
      exact (main_theorem_33.derivation_wronskian_scaling_residue_map_and_valuation_subring D' _ _ kernel_nonzero).symm
    have hlt := (main_theorem_33.residue_map_eq_zero_iff hφ hsum.1).1 house_zero_eq_zero_house_function_and_theta_polynomials
    have hle := (hu.2 _).1 hlt
    rw [← O.valuation_le_one_iff, map_div₀]
    exact (div_le_one₀ ((Valuation.pos_iff _).2 hu.1)).2 hle
  · show ∑ b, reindexed_matrix_det D (Fin.cons (modular_existence_of_good_triple b / ∏ k, cone_u_mem b k) (cone_u_mem b)) ∈ O
    refine sum_mem fun b _ => ?_
    have frame_derivative_formula : ∀ k, cone_u_mem b k ≠ 0 := fun k => main_theorem_33.valuation_eq_one_implies_ne_zero ((inv_g_succ_le_one b).2 k)
    rw [main_theorem_33.derivation_wronskian_scaling_residue_map_and_valuation_subring D (modular_existence_of_good_triple b) (cone_u_mem b) frame_derivative_formula]
    exact (main_theorem_33.residue_map_unit_div hφ (main_theorem_33.mem_valuation_subring D closed_under_d _
      (main_theorem_33.cons_mem_valuation_subring (inv_g_succ_le_one b).1 fun k => main_theorem_33.unit_valuation_one_in_H ((inv_g_succ_le_one b).2 k)))
      (main_theorem_33.valuation_prod_eq_one _ (inv_g_succ_le_one b).2)).2.2.1


end bounded_height_framework.schanuel_main
