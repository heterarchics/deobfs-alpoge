module

public import Proofs.power_bound_arithmetic_lemmas
public import Proofs.poly_circuit_encoding
import Proofs.ramsey_shifted_bound

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
set_option maxRecDepth 8000
variable {l a n index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.mass_structure k ↪ Fin a) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F)
abbrev rational_submodule (index_degree l a n : ℕ) := Fin index_degree ⊕ Fin a × Fin l ⊕ Fin a × Fin n
def product_construction_with_shift (perm_cond_hyp : Fin index_degree → F) (sh : Fin a × Fin l → F) (u : Fin a → galois_setting l) : weight_data :=
  ∏ k, if perm_cond_hyp = cd k then 𝓜.base k fun r p => u (e k r) (p + fun i => sh (e k r, i)) else 1
def is_annihilated_by_ad {J T V : Type} [Zero T] [Zero V] (t : J → T) (v : J → V) : Prop :=
  ∀ j j' : Option J, j.elim 0 t = j'.elim 0 t → j.elim 0 v = j'.elim 0 v
lemma injective_pairing_factorization {J A T V : Type} [Zero T] [Zero V] {c : Option A ↪ T} (hc : c none = 0) (t : J → Option A)
    (v : J → V) : is_annihilated_by_ad (fun j => c (t j)) v ↔
      ∃ w : A → V, (∀ i, (∀ j, t j ≠ some i) → w i = 0) ∧ ∀ j, v j = (t j).elim 0 w := by
  simp only [is_annihilated_by_ad, Option.forall, Option.elim_none, Option.elim_some, ← hc, c.injective.eq_iff]
  refine ⟨fun h => ⟨fun i => if h : ∃ j, t j = some i then v h.choose else 0,
    fun i hi => dif_neg (not_exists.2 hi), fun j => ?_⟩, fun ⟨w, _, h⟩ => ?_⟩
  · rcases ht : t j with _ | i
    · exact (h.2 j).1 ht
    · have : ∃ j, t j = some i := ⟨j, ht⟩
      rw [Option.elim_some, dif_pos this]
      exact (h.2 j).2 _ (ht.trans this.choose_spec.symm)
  · simp only [h]
    exact ⟨⟨fun _ => trivial, fun j e => by rw [← e]; rfl⟩, fun j => ⟨fun e => by rw [e]; rfl, fun j' e => by rw [e]⟩⟩

variable {index_type_c sort_tag : Type} [Fintype index_type_c] [Fintype sort_tag]
def set_indicator_representation (snd_equivariant_maps_and_constructible_functions_2 : index_type_c → rational_submodule index_degree l a n → F) (eval_composed_with_w_nonzero : sort_tag → Fin n → F) (w : sort_tag → galois_setting l) : weight_data :=
  ∑ u : index_type_c × Fin a → galois_setting l, is_unit_of_is_unit_submodule (is_annihilated_by_ad (Sum.elim (fun j k => snd_equivariant_maps_and_constructible_functions_2 j.1 (.inr (.inr (j.2, k)))) eval_composed_with_w_nonzero) (Sum.elim u w)) *
    ∏ j, product_construction_with_shift e cd (fun k => snd_equivariant_maps_and_constructible_functions_2 j (.inl k)) (fun k => snd_equivariant_maps_and_constructible_functions_2 j (.inr (.inl k))) fun r => u (j, r)

private lemma satisfying_assignment_bound [Val] {ι : Type} {s : ℕ} (h : ∀ k, bidegree_submodule s (𝓜.base k)) (perm_cond_hyp : Fin index_degree → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → bool_vec l → ι) :
    is_pi_partial_homeomorph (card 𝓜.bool_prod_fin_succ2 + (card 𝓜.bool_prod_fin_succ2 * (5 * index_degree + 1) + (a * 2 ^ l +
      (a * (1000 * (2 ^ l + 2 ^ l) * (l + 1 + 1) * (l + 1 + 1) ^ 2) + card 𝓜.bool_prod_fin_succ2 * (10 * s))))) fun x =>
      product_construction_with_shift e cd (fun k => x (perm_cond_hyp k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  have h_transcendence_cone := expressible_with_equality_constraint.function_from_p (g := fun (x : ι → F) k => is_unit_of_is_unit_submodule ((fun i => x (perm_cond_hyp i)) = cd k)) fun k => ramsey_bound_equality_check perm_cond_hyp (cd k)
  have args := expressible_with_equality_constraint.Sub_prod fun r => ramsey_bound_with_shift (ι := ι ⊕ 𝓜.bool_prod_fin_succ2) (fun i => .inl (sh (r, i))) fun p => .inl (u r p)
  have ops := measurable_finprod fun k => support_restriction_preserves_condition ((ι ⊕ 𝓜.bool_prod_fin_succ2) ⊕ Fin a × bool_vec l) _ _ _ (depends_on_single_coord.G_base_variable (.inl (.inr k)))
    (measurable_precompose (h k) fun p => .inr (e k p.1, p.2))
  refine (h_transcendence_cone.use (args.use ops)).mono (by simp) fun x => ?_
  simp only [product_construction_with_shift, Sum.elim_inl, Sum.elim_inr, bool_to_field_eq_one_iff_circuit_complexity_encoding_3]

private lemma satisfying_assignment_q_bound [Val] {ι : Type} {s q : ℕ} (h : ∀ k, bidegree_submodule s (𝓜.base k)) (perm_cond_hyp : Fin index_degree → ι)
    (sh : Fin a × Fin l → ι) (u : Fin a → bool_vec l → ι) (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 999 ≤ q)
    (h_g3_fixed : 1000 ≤ q) (h4 : l ≤ q) (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) : is_pi_partial_homeomorph (s * q ^ 25) fun x =>
      product_construction_with_shift e cd (fun k => x (perm_cond_hyp k)) (fun k => x (sh k)) fun r p => x (u r p) := by
  refine degree_monotone_circuit_complexity_encoding (satisfying_assignment_bound e cd h perm_cond_hyp sh u) ?_
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  have hl : l + 1 + 1 ≤ q ^ 2 := by nlinarith
  have hk : 5 * index_degree + 1 ≤ q ^ 2 := by nlinarith
  have h_transcendence_cone : card 𝓜.bool_prod_fin_succ2 + card 𝓜.bool_prod_fin_succ2 * (5 * index_degree + 1) ≤ s * q ^ 5 :=
    le_trans (le_trans (by pb) (pow_le_pow_of_le_sorting_network_permutation_bounds (by omega))) (Nat.le_mul_of_pos_left _ (by omega))
  rw [← add_assoc]
  generalize 2 ^ l = L at *
  nb

private lemma satisfying_assignment_n_bound [Val] {ι : Type} [Nonempty ι] {s σ q N : ℕ} (h : ∀ k, bidegree_submodule s (𝓜.base k))
    (snd_equivariant_maps_and_constructible_functions_2 : index_type_c → rational_submodule index_degree l a n → ι) (eval_composed_with_w_nonzero : sort_tag → Fin n → ι) (w : sort_tag → bool_vec l → ι) (hi : card index_type_c ≤ N) (ho : card sort_tag ≤ N)
    (hN : 1 ≤ N) (hσ : N * (a + 2) ≤ 2 ^ σ) (hσ' : σ + 1 ≤ q ^ 2) (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 999 ≤ q)
    (h_g3_fixed : 1000 ≤ q) (h4 : l ≤ q) (h5 : n ≤ 2 ^ l) (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) : is_pi_partial_homeomorph (N * (s * q ^ 50)) fun x =>
      set_indicator_representation e cd (fun j k => x (snd_equivariant_maps_and_constructible_functions_2 j k)) (fun j k => x (eval_composed_with_w_nonzero j k)) fun j k => x (w j k) := by
  have role_composition_with_sign_type : card (Option (index_type_c × Fin a ⊕ sort_tag)) ≤ N * (a + 2) := by simp; nlinarith
  have cons := fin_cons_eval_definable (ι ⊕ (index_type_c × Fin a) × bool_vec l) _ (Fin n) (bool_vec l) σ
    (fun x j => j.elim 0 (Sum.elim (fun j k => x (.inl (snd_equivariant_maps_and_constructible_functions_2 j.1 (.inr (.inr (j.2, k)))))) fun j k => x (.inl (eval_composed_with_w_nonzero j k))))
    (fun x j => j.elim 0 (Sum.elim (fun j p => x (.inr (j, p))) fun j p => x (.inl (w j p)))) (role_composition_with_sign_type.trans hσ)
    (by rintro (_ | _ | _) _; exacts [depends_on_single_coord.const _, depends_on_single_coord.G_base_variable _, depends_on_single_coord.G_base_variable _])
    (by rintro (_ | _ | _) _; exacts [depends_on_single_coord.const _, depends_on_single_coord.G_base_variable _, depends_on_single_coord.G_base_variable _])
  have section_start_20 := measurable_finprod fun j => satisfying_assignment_q_bound (ι := ι ⊕ (index_type_c × Fin a) × bool_vec l) e cd h (fun k => .inl (snd_equivariant_maps_and_constructible_functions_2 j (.inl k)))
    (fun k => .inl (snd_equivariant_maps_and_constructible_functions_2 j (.inr (.inl k)))) (fun r p => .inr ((j, r), p)) h2 h3 h_g3_fixed h4 reduction_coordinate_height_dichotomy
  refine (measurable_sum_elim (cons.mul section_start_20)).mono ?_ fun x => by rw [set_indicator_representation, ← sum_curry_pair_type]; rfl
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, ZMod.card]
  have : Fact (2 ≤ q) := ⟨by omega⟩
  have hL : 0 < 2 ^ l := by positivity
  generalize 2 ^ l = L at *
  have sq_le_refl := le_refl (s * q ^ 25)
  calc _ ≤ N * a * L + (1000 * (N * (a + 2)) * (n + L + 1) * (σ + 1) ^ 2 + N * (s * q ^ 25)) := by gcongr
    _ = N * (a * L + (1000 * (a + 2) * (n + L + 1) * (σ + 1) ^ 2 + s * q ^ 25)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by nb)

private lemma eval_one_or_base (hc : cd.Injective) (perm_cond_hyp sh u) :
    product_construction_with_shift e cd perm_cond_hyp sh u = 1 ∨ ∃ k x, product_construction_with_shift e cd perm_cond_hyp sh u = 𝓜.base k x := by
  by_cases h : ∃ k, perm_cond_hyp = cd k
  · obtain ⟨k, rfl⟩ := h
    exact .inr ⟨k, _, by simp only [product_construction_with_shift, hc.eq_iff, Fintype.prod_ite_eq]; rfl⟩
  · exact .inl (prod_eq_one fun k _ => ite_eq_right fun hk => h ⟨k, hk⟩)

private lemma eval_range_preservation {lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, support_in_range lo hi (𝓜.base k x)) (snd_equivariant_maps_and_constructible_functions_2 : index_type_c → rational_submodule index_degree l a n → F)
    (eval_composed_with_w_nonzero : sort_tag → Fin n → F) (w : sort_tag → galois_setting l) : support_in_range lo hi (set_indicator_representation e cd snd_equivariant_maps_and_constructible_functions_2 eval_composed_with_w_nonzero w) := by
  refine support_in_range.G_sum fun u _ => (is_sign_type_value.is_unit_of_is_unit_submodule _).poly_range_in_domain.mul (support_in_range.prod_2 fun j _ => ?_)
  rcases eval_one_or_base e cd hc _ _ _ with h1 | ⟨k, x, h1⟩ <;> rw [h1]
  exacts [is_sign_type_value.one_2.poly_range_in_domain, h k x]

private lemma eval_size_bound_circuit_complexity_encoding {D equiv_fin_to_finsupp : ℕ} (hc : cd.Injective) (h : ∀ k x, hermitian_norm D (𝓜.base k x) ≤ 2 ^ equiv_fin_to_finsupp)
    (snd_equivariant_maps_and_constructible_functions_2 : index_type_c → rational_submodule index_degree l a n → F) (eval_composed_with_w_nonzero : sort_tag → Fin n → F) (w : sort_tag → galois_setting l) :
    hermitian_norm D (set_indicator_representation e cd snd_equivariant_maps_and_constructible_functions_2 eval_composed_with_w_nonzero w) ≤ 2 ^ (card index_type_c * (a * 2 ^ l + equiv_fin_to_finsupp)) := by
  have shifted_norm_bound : ∀ perm_cond_hyp sh u, hermitian_norm D (product_construction_with_shift e cd perm_cond_hyp sh u) ≤ 2 ^ equiv_fin_to_finsupp := fun perm_cond_hyp sh u => by
    rcases eval_one_or_base e cd hc perm_cond_hyp sh u with h1 | ⟨k, x, h1⟩ <;> rw [h1]
    exacts [weight_one.trans_le (one_le_pow₀ one_le_two), h k x]
  have term : ∀ (p : Prop) (f : index_type_c → weight_data), (∀ j, hermitian_norm D (f j) ≤ 2 ^ equiv_fin_to_finsupp) →
      hermitian_norm D (is_unit_of_is_unit_submodule p * ∏ j, f j) ≤ 2 ^ (card index_type_c * equiv_fin_to_finsupp) := fun p f hf =>
    calc _ ≤ hermitian_norm D (is_unit_of_is_unit_submodule p) * hermitian_norm D (∏ j, f j) := sup_det_mul_bound
      _ ≤ 1 * ∏ _j : index_type_c, (2 : ℝ) ^ equiv_fin_to_finsupp := mul_le_mul (weight_valuation_le_one p)
          ((weight_finset_prod_le_circuit_complexity_encoding _ _).trans (prod_le_prod₀ (fun j _ => sup_det_nonneg _ _) fun j _ => hf j))
          (sup_det_nonneg _ _) zero_le_one
      _ = _ := by simp [← pow_mul, mul_comm]
  refine (weight_finset_sum_le_public _ _).trans ((sum_le_card_nsmul _ _ _ fun u _ => term _ _ fun j => shifted_norm_bound _ _ _).trans_eq ?_)
  simp only [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ZMod.card, nsmul_eq_mul, ← pow_mul]
  push_cast
  rw [← pow_add]
  congr 1
  ring

private lemma eval_zero_is_one (h0 : ∀ k, cd k ≠ 0) : set_indicator_representation e cd (0 : index_type_c → rational_submodule index_degree l a n → F) (0 : sort_tag → Fin n → F) 0 = 1 := by
  have h_product_shift_zero : ∀ sh u, product_construction_with_shift e cd (fun _ => 0) sh u = 1 := fun sh u =>
    prod_eq_one fun k _ => ite_eq_right fun hk => h0 k hk.symm
  have mv_poly_zero_coeff : ∀ u : index_type_c × Fin a → galois_setting l, is_annihilated_by_ad (Sum.elim (fun (_ : index_type_c × Fin a) (_ : Fin n) => (0 : F)) (0 : sort_tag → Fin n → F))
      (Sum.elim u (0 : sort_tag → galois_setting l)) ↔ u = 0 := fun u => by
    refine ⟨fun H => funext fun j => H (some (.inl j)) none rfl, ?_⟩
    rintro rfl (_ | _ | _) (_ | _ | _) - <;> rfl
  simp only [set_indicator_representation, Pi.zero_apply, h_product_shift_zero, mv_poly_zero_coeff]
  exact (sum_ite_eq_right 0 _).trans prod_const_one

variable (J M γ : ℕ)
abbrev sigma_index_type := Σ j : Fin (J + 1), Fin (2 ^ (M - j))
abbrev sigma_pair_index_type := Σ p : sigma_index_type J M, Fin (2 ^ p.1.1 * 1)
abbrev is_minimal_regular_neg (index_degree l a : ℕ) := sigma_index_type J M × Bool × Fin (2 ^ J * γ + 1) × rational_submodule index_degree l a J
end
noncomputable section
variable {l a index_degree : ℕ} {𝓜 : decision_tree_structure l} (e : ∀ k, 𝓜.mass_structure k ↪ Fin (a + 1)) (cd : 𝓜.bool_prod_fin_succ2 → Fin index_degree → F) (J M γ : ℕ)
def product_over_sigma_def (x : is_minimal_regular_neg J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × bool_vec l → F) : weight_data :=
  ∏ p : sigma_index_type J M, set_indicator_representation e cd (fun (s : Fin (2 ^ p.1.1 * γ)) k => x (.inl (p, false, Fin.ofNat _ s, k)))
    (fun (s : Fin (2 ^ p.1.1 * 1)) k => x (.inl (p, true, Fin.ofNat _ s, .inr (.inr (0, k)))))
    fun s b => x (.inr (⟨p, s⟩, b))
variable {J M γ}
private lemma sigma_sum_power_of_two (h : J ≤ M) (t : ℕ) : ∑ p : sigma_index_type J M, 2 ^ p.1.1 * t = (J + 1) * 2 ^ M * t := by
  have cls : ∀ j : Fin (J + 1), ∑ _p : Fin (2 ^ (M - j)), 2 ^ j.1 * t = 2 ^ M * t := fun j => by
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  simp only [Fintype.sum_sigma, cls]
  simp [mul_assoc]
lemma sigma_pair_cardinality (h : J ≤ M) : card (sigma_pair_index_type J M) = (J + 1) * 2 ^ M := by
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin, mul_one] using sigma_sum_power_of_two h 1
lemma input_tuple_cardinality_bound (h : J ≤ M) :
    card (is_minimal_regular_neg J M γ index_degree l a) ≤ (J + 1) * 2 ^ M * (2 * (2 ^ J * γ + 1)) * (index_degree + a * (l + J)) := by
  have option_eval_helper : card (sigma_index_type J M) ≤ card (sigma_pair_index_type J M) :=
    Fintype.card_le_of_injective (fun p => ⟨p, 0, by positivity⟩) fun _ _ h => congrArg Sigma.fst h
  rw [Fintype.card_prod, mul_assoc _ (2 * _), ← sigma_pair_cardinality h]
  exact Nat.mul_le_mul option_eval_helper (by simp [mul_assoc, mul_add a])
lemma product_over_sigma_zero_is_one (h0 : ∀ k, cd k ≠ 0) : product_over_sigma_def e cd J M γ 0 = 1 := prod_eq_one fun p _ => eval_zero_is_one e cd h0
theorem main_bound_existence_circuit_complexity_encoding [Val] {s q : ℕ} (h : ∀ k, bidegree_submodule s (𝓜.base k)) (hM : J ≤ M) (hγ : 1 ≤ γ) (h1 : 2 ^ J * γ ≤ 2 ^ l)
    (h2 : card 𝓜.bool_prod_fin_succ2 + index_degree ≤ q) (h3 : a + 1000 ≤ q) (h4 : l ≤ q) (h5 : J ≤ l) (reduction_coordinate_height_dichotomy : 2 ^ l ≤ s) :
    is_pi_partial_homeomorph ((J + 1) * 2 ^ M * γ * (s * q ^ 50)) (product_over_sigma_def e cd J M γ) := by
  have : Nonempty (is_minimal_regular_neg J M γ index_degree l (a + 1) ⊕ sigma_pair_index_type J M × bool_vec l) :=
    ⟨.inr (⟨⟨0, 0, by positivity⟩, 0, by positivity⟩, 0)⟩
  have left_kernel_of_one_minus_eps : J ≤ 2 ^ l := h5.trans Nat.lt_two_pow_self.le
  have lemma_nat_inequality : ∀ p : sigma_index_type J M, 2 ^ p.1.1 * γ * (a + 1 + 2) ≤ 2 ^ (l + q) := fun p => by
    have := Nat.mul_le_mul_right γ (primrec2_double_plus_one (by omega : p.1.1 ≤ J))
    have := Nat.lt_two_pow_self (n := q)
    rw [pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  refine degree_monotone_circuit_complexity_encoding (is_pi_partial_homeomorph.finite_product_polynomials fun p : sigma_index_type J M => satisfying_assignment_n_bound e cd h (N := 2 ^ p.1.1 * γ) _ _ _ (by simp) (by simpa)
    (Nat.mul_pos (by positivity) hγ) (lemma_nat_inequality p) (by nlinarith) h2 (by omega) (by omega) h4 left_kernel_of_one_minus_eps reduction_coordinate_height_dichotomy) ?_
  simp only [mul_assoc (2 ^ _) γ, sigma_sum_power_of_two hM, mul_assoc _ γ, le_refl]
theorem constructed_element_bound {D equiv_fin_to_finsupp lo hi : ℕ} (hc : cd.Injective) (h : ∀ k x, hermitian_norm D (𝓜.base k x) ≤ 2 ^ equiv_fin_to_finsupp ∧ support_in_range lo hi (𝓜.base k x))
    (hM : J ≤ M) (x) : hermitian_norm D (product_over_sigma_def e cd J M γ x) ≤ 2 ^ ((J + 1) * 2 ^ M * γ * ((a + 1) * 2 ^ l + equiv_fin_to_finsupp)) ∧
      support_in_range lo hi (product_over_sigma_def e cd J M γ x) := by
  refine ⟨(weight_finset_prod_le_circuit_complexity_encoding _ _).trans ?_, support_in_range.prod_2 fun p _ => eval_range_preservation e cd hc (fun k x => (h k x).2) _ _ _⟩
  refine (prod_le_prod₀ (fun p _ => sup_det_nonneg _ _) fun p _ => eval_size_bound_circuit_complexity_encoding e cd hc (fun k x => (h k x).1) _ _ _).trans_eq ?_
  simp only [prod_pow_eq_pow_sum, Fintype.card_fin, mul_assoc (2 ^ _) γ, sigma_sum_power_of_two hM, mul_assoc _ γ]

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence
