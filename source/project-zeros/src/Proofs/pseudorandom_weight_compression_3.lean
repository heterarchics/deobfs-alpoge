module
public import Proofs.fiber_count_decomposition
public import Proofs.pseudorandom_weight_compression
public import Proofs.pseudorandom_weight_compression_2

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι C R : Type} [Fintype C] {T r v w m D h₀ : ℕ} {H : ℕ → ℕ}

lemma existence_of_computation_function (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (vr : C → Fin (r + 1)) {y : (ι → F) → C → Fin v → F} {ad : (ι → F) → Fin T → F}
    (hy : ∀ c i, depends_on_single_coord (y · c i)) (hd : ∀ i, depends_on_single_coord (ad · i)) :
    ∃ Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties, expressible_by_small_shifted_circuit (3000 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g, ad (x g) = g) → (∀ g c, fin_function_fin_equiv_combinatorics (y (x g) c) ≤ m) →
        Θ x = action_2 H D vr fun g c => fin_function_fin_equiv_combinatorics (y (x g) c) := by
  classical
  have : Nonempty (ι ⊕ Fin (r + 1) × Fin w) := ⟨.inr (0, ⟨0, hw⟩)⟩
  have hy' : ∀ c i, depends_on_single_coord fun z : ι ⊕ Fin (r + 1) × Fin w → F => y (fun i => z (.inl i)) c i :=
    fun c i => (hy c i).reindex_2 _
  have ho : ∀ j k, depends_on_single_coord fun z : ι ⊕ Fin (r + 1) × Fin w → F => z (.inr (j, k)) := fun j k => Comp.depends_on_single_coord.block_to_move _
  have hd' : ∀ i, depends_on_single_coord fun z : ι ⊕ Fin (r + 1) × Fin w → F => ad (fun i => z (.inl i)) i :=
    fun i => (hd i).reindex_2 _
  have hB : card (bool_vec T) = 2 ^ T := by simp [bool_vec]
  have hoff : ∀ j, partial_sum_by_rank vr (fun (_ : bool_vec T) _ => D) j ≤ 2 ^ T * (card C * m) := fun j => by
    simpa [hB] using partial_sum_bound_pseudorandom_weight_compression vr (n := fun (_ : bool_vec T) (_ : C) => D) (fun _ _ => hD) j
  obtain ⟨h_pseudorandom_witness, h3, eval_rename_sum_inr_eq_aeval_map⟩ := existence_of_bounded_function_from_slices (T := T) (fun k => ho (Fin.last r) k) hd' h₀
    (off := partial_sum_by_rank vr (fun (_ : bool_vec T) _ => D) (Fin.last r)) ((hoff _).trans_lt hm)
  have h1 := shifted_prefix_sum_approx_bound (T := T) vr hy' ho
  have h2 := forall_shift_bound (T := T) (universal_quantifier_measure_bound fun j => interval_rank_counting (fun k => ho j k) (H 0)
    (partial_sum_by_rank vr (fun (_ : bool_vec T) _ => D) j) (H j))
  refine ⟨_, approx_monotone_increasing (approx_sum_type_extend (approx_mul_circuit_complexity_encoding_3 (approx_mul_circuit_complexity_encoding_3 h1 h2) h3)) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have a1 : (r + 1) * (10 * w + 2) + (r + 1) * w ≤ 12 * ((r + 1) * (T + r + 5) * (w + 1)) := by
      have : w + 1 ≤ (T + r + 5) * (w + 1) := Nat.le_mul_of_pos_left _ (by omega)
      nlinarith
    have a2 : T + w + 1 ≤ (r + 1) * (T + r + 5) * (w + 1) := by
      have : T + w + 1 ≤ (T + r + 5) * (w + 1) := by nlinarith
      rw [mul_assoc]; exact this.trans (Nat.le_mul_of_pos_left _ (by omega))
    have a3 : (r + 1) * (T + (r + 1) + 4) = (r + 1) * (T + r + 5) := by ring
    rw [a3]
    nlinarith
  · intro x hx hxm
    set n : bool_vec T → C → ℕ := fun g c => fin_function_fin_equiv_combinatorics (y (x g) c) with hn
    have hN : ∀ j, partial_sum_by_rank vr n j < 2 ^ w := fun j => by
      have := partial_sum_bound_pseudorandom_weight_compression vr (n := n) (fun g c => hxm g c) j
      rw [hB] at this; omega
    let index_three : bool_vec T → Fin (r + 1) × Fin w → F := fun _ q => inv_fun_decode w (partial_sum_by_rank vr n q.1) q.2
    have corollary_Q : ∀ g j, fin_function_fin_equiv_combinatorics (fun k => index_three g (j, k)) = partial_sum_by_rank vr n j := fun g j => binary_inverse_left (hN j)
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_eq_single index_three (fun b _ hb => ?_) (by simp)]
    · rw [positive_eq_one (fun j g => by rw [corollary_Q g]; rfl), one_mul]
      by_cases hW : parameter_conditions H D vr n
      · have hl := hW (Fin.last r)
        simp only [Fin.val_last, hH] at hl
        rw [positive_eq_one (fun g j => by rw [corollary_Q g]; exact hW j), one_mul,
          eval_rename_sum_inr_eq_aeval_map _ (partial_sum_by_rank vr n (Fin.last r)) (fun g => hx g) (fun g => corollary_Q g _) (by omega) (by rw [h0] at hl; omega)]
        simp [action_2, hW]
      · rw [negative_eq_zero (fun h => hW fun j => by simpa [corollary_Q] using h 0 j), zero_mul]
        simp [action_2, hW]
    · rw [negative_eq_zero, zero_mul, zero_mul]
      intro hP
      apply hb
      funext g q
      exact congrFun (encoding_injective_combinatorics ((hP q.1 g).trans (corollary_Q g q.1).symm)) q.2

structure key_structure_pseudorandom_weight_compression (C R : Type) (r v m : ℕ) where
  var : C → Fin r
  sg : C → (R → F) → SignType
  nb : C → (R → F) → Fin v → F
  h_circuit_expressible : ∀ c, expressible_by_small_circuit_val 1 fun x => (sg c x : valuation_and_derivative_properties)
  h_unit_submodule : ∀ c k, expressible_by_small_circuit_val 1 fun x : R ⊕ Unit → F => of_submodule (x (.inr ()) = nb c (fun t => x (.inl t)) k)
  counting_of_surjective_bound : ∀ c x, fin_function_fin_equiv_combinatorics (nb c x) ≤ m

lemma existence_of_product_computation_function (hH : H r = H 0) (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (card C * m) < 2 ^ w)
    (hD : D ≤ m) (K : key_structure_pseudorandom_weight_compression C R (r + 1) v m) (arg : C → R → bool_vec T × ι) (ad : Fin T → ι) :
    ∃ Θ : (bool_vec T → ι → F) → valuation_and_derivative_properties, expressible_by_small_shifted_circuit (3002 * (card C * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) Θ ∧
      ∀ x, (∀ g i, x g (ad i) = g i) →
        Θ x = (((∏ g, ∏ c, (K.sg c fun t => x (g + (arg c t).1) (arg c t).2 : ℤ)) *
          action_2 H D K.var fun g c => fin_function_fin_equiv_combinatorics (K.nb c fun t => x (g + (arg c t).1) (arg c t).2) : ℤ) : valuation_and_derivative_properties) := by
  classical
  have hy : ∀ c i, depends_on_single_coord fun z : ι ⊕ C × Fin v → F => z (.inr (c, i)) := fun c i => Comp.depends_on_single_coord.block_to_move _
  have hd : ∀ i, depends_on_single_coord fun z : ι ⊕ C × Fin v → F => z (.inl (ad i)) := fun i => Comp.depends_on_single_coord.block_to_move _
  obtain ⟨term_arzmaz, h_compressor, em⟩ := existence_of_computation_function (T := T) (ι := ι ⊕ C × Fin v) hH h0 hw hm hD K.var
    (y := fun z c i => z (.inr (c, i))) (ad := fun z i => z (.inl (ad i))) hy hd
  have hc : expressible_by_small_circuit (card C * (card (Fin v) * 1)) fun q : bool_vec T × (ι ⊕ C × Fin v) → F =>
      of_submodule (∀ c k, q (0, .inr (c, k)) = K.nb c (fun t => q ((arg c t).1, .inl (arg c t).2)) k) :=
    universal_quantifier_measure_bound fun c => universal_quantifier_measure_bound fun k => measurable_congr_circuit_complexity_encoding (reindex_preserves_measure (expressible_by_small_circuit.lift (K.h_unit_submodule c k))
      (Sum.elim (fun t => ((arg c t).1, Sum.inl (arg c t).2)) fun _ => (0, Sum.inr (c, k)))) fun q => rfl
  have hs : expressible_by_small_circuit (card C * 1) fun q : bool_vec T × ι → F => ∏ c, ((K.sg c fun t => q (arg c t) : SignType) : valuation_and_derivative_properties) :=
    product_measure_bound fun c => reindex_preserves_measure (expressible_by_small_circuit.lift (K.h_circuit_expressible c)) (arg c)
  refine ⟨_, approx_monotone_increasing (approx_mul_circuit_complexity_encoding_3 (approx_product_shift hs) (approx_sum_type_extend (approx_mul_circuit_complexity_encoding_3 (forall_shift_pair_bound hc) h_compressor))) ?_ fun _ => rfl, ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, mul_one]
    generalize (r + 1) * (T + r + 5) * (w + 1) = X
    generalize card C = a
    ring_nf; omega
  · intro x hx
    let index_three : bool_vec T → C × Fin v → F := fun g q => K.nb q.1 (fun t => x (g + (arg q.1 t).1) (arg q.1 t).2) q.2
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero]
    rw [Finset.sum_eq_single index_three (fun b _ hb => ?_) (by simp)]
    · rw [positive_eq_one (fun g c k => rfl), one_mul, em _ (fun g => funext fun i => hx g i)
        (fun g c => K.counting_of_surjective_bound c fun t => x (g + (arg c t).1) (arg c t).2)]
      push_cast
      rfl
    · rw [negative_eq_zero, zero_mul]
      intro hP
      exact hb (funext fun g => funext fun q => hP g q.1 q.2)

omit [Val] [Fintype C] in
def key_structure_pseudorandom_weight_compression.preimage_2 {C' : Type} (K : key_structure_pseudorandom_weight_compression C R r v m) (f : C' → C) : key_structure_pseudorandom_weight_compression C' R r v m :=
  ⟨fun c => K.var (f c), fun c => K.sg (f c), fun c => K.nb (f c), fun _ => K.h_circuit_expressible _, fun _ => K.h_unit_submodule _,
    fun _ => K.counting_of_surjective_bound _⟩

omit [Val] in
theorem evaluation_scaling_theorem {V : Val} {s α : ℕ} {I : Type} {Φ : I → (bool_vec T → ι → F) → valuation_and_derivative_properties} (hH : H r = H 0)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (hw : 0 < w) (hm : 2 ^ T * (s * m) < 2 ^ w) (hD : D ≤ m)
    (K : key_structure_pseudorandom_weight_compression (@circuit_element V) (@height_bound_number_field V) (r + 1) v m) (hK : ∀ f x, @circuit_element.ev V f x =
      AddMonoidAlgebra.single (Finsupp.single (K.var f : ℕ) ((fin_function_fin_equiv_combinatorics (K.nb f x) : ℤ) - D)) (K.sg f x : ℤ))
    (h : @uniformly_expressible_family V _ _ _ s α Φ) : ∃ Ψ : I → (bool_vec T → ι → F) → ℤ,
      @uniformly_expressible_family Val.sub_base_case _ _ _ (3003 * (s * (v + 1) + (r + 1) * (T + r + 5) * (w + 1) + h₀)) (α + T)
        (fun i x => (Ψ i x : valuation_and_derivative_properties)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * phi_from_scaled H (r + 1) (single_element_monomial (Finsupp.single 0 (H 0)) * Φ i x) := by
  classical
  obtain ⟨E, _, Θ, d, hE, ⟨A, residue_norm_map, _, _, arg, rel, hA, hc_le_n, hΘ⟩, hd⟩ := h
  have h_pos_expr : 2 ^ T * (card residue_norm_map * m) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc_le_n)) hm
  obtain ⟨compressor_witness, h_theta_4, cylinder_indicator⟩ := @existence_of_product_computation_function Val.sub_base_case (((E ⊕ Fin T) ⊕ ι) ⊕ A) residue_norm_map (@height_bound_number_field V) _ T r v w m D h₀ H hH h0 hw h_pos_expr hD
    (K.preimage_2 rel) (fun c t => ((arg c t).1, Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a)))
      fun j => .inl (.inr j)) .inr (arg c t).2)) (fun j => .inl (.inl (.inr j)))
  refine ⟨fun i x => ∑ u : bool_vec T → A → F, (∏ g, ∏ c, (K.sg (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2 : ℤ)) *
      action_2 H D (fun c => K.var (rel c)) fun g c => fin_function_fin_equiv_combinatorics (K.nb (rel c) fun t =>
      Sum.elim (Sum.elim (d i (g + (arg c t).1)) (x (g + (arg c t).1))) (u (g + (arg c t).1)) (arg c t).2),
    ⟨E ⊕ Fin T, inferInstance, fun z => ∑ u : bool_vec T → A → F, compressor_witness fun g => Sum.elim (z g) (u g),
      fun i g => Sum.elim (d i g) g, ?_, @approx_monotone_increasing Val.sub_base_case _ _ _ _ _ _ (@approx_sum_type_extend Val.sub_base_case _ _ _ A _ _ h_theta_4) ?_
      fun _ => rfl, ?_⟩, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega
  · have := Nat.mul_le_mul_right (v + 1) hc_le_n
    have : s ≤ s * (v + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · intro i x
    have key : ∀ g u (p : (E ⊕ ι) ⊕ A), Sum.elim (Sum.elim (Sum.elim (d i g) g) (x g)) u
        (Sum.elim (Sum.elim (fun a => .inl (.inl (.inl a))) fun j => .inl (.inr j)) .inr p) =
        Sum.elim (Sum.elim (d i g) (x g)) u p := by
      rintro g u ((a | a) | a) <;> rfl
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [cylinder_indicator _ fun g j => rfl]
    simp only [key, key_structure_pseudorandom_weight_compression.preimage_2]
    push_cast
    rfl
  · intro i x
    rw [← hd i x, hΘ]
    simp only [hK]
    rw [Finset.mul_sum, phi_from_scaled, evaluation_finite_sum_circuit_complexity_encoding, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← phi_from_scaled, algebraic_identity_with_products hH (fun c => K.var (rel c))]
    push_cast
    rfl

end
end entropy_decomposition_determinant.circuit_complexity_encoding.polynomial_eval_degree
