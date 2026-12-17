module
public import Proofs.combinatorial_witness_bounds
public import Proofs.permutation_multilinear_decomp

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
open Finset sorting_network_permutation_bounds Classical
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.sub_base_case

variable {ι X coproduct_type has_unit_determinant_submatrix : Type} [Fintype X]

def fintype_index (z : X) : ℕ := Fintype.equivFin X z
lemma injective_combinatorial_witness_bounds : (fintype_index : X → ℕ).Injective :=
  Fin.val_injective.comp (Fintype.equivFin X).injective
lemma lt_card (z : X) : fintype_index z < card X :=
  (Fintype.equivFin X z).isLt

def cycle_ranking (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, triple_complementary_flag (fintype_index y) (a (ρ y)) (a y)

lemma perm_cycle_coloring_property (ρ : Equiv.Perm X) : (∀ y i, cycle_ranking ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, triple_complementary_flag (fintype_index y) (b (ρ y)) (b y)) ↔ b = cycle_ranking ρ) ∧
    ∀ y z, cycle_ranking ρ y 0 = cycle_ranking ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, hlt, hiff, huniq, -, -⟩ := zmod_polynomial_update ρ⁻¹ fintype_index injective_combinatorial_witness_bounds lt_card
  have key : ∀ b : X → Fin 3 → ℕ, (∀ y, triple_complementary_flag (fintype_index y) (b (ρ y)) (b y)) ↔ b = a := by
    intro b
    rw [← hiff b]
    constructor
    · intro h y; simpa using h (ρ⁻¹ y)
    · intro h y; simpa using h (ρ y)
  have hl : cycle_ranking ρ = a := (key _).1 (Classical.epsilon_spec (p := fun a => ∀ y, triple_complementary_flag (fintype_index y) (a (ρ y)) (a y))
    ⟨a, (key a).2 rfl⟩)
  subst hl
  have hL := (key (cycle_ranking ρ)).2 rfl
  have stepwise_additive_walk : ∀ n y, cycle_ranking ρ y 1 = n → ∃ s, ρ.SameCycle y s ∧ cycle_ranking ρ s 1 = 0 ∧ cycle_ranking ρ s 0 = cycle_ranking ρ y 0 := by
    intro n
    induction n with
    | zero => exact fun y h => ⟨y, .refl _ _, h, rfl⟩
    | succ n ih =>
      intro y hy
      obtain ⟨h0, -, h2, h3⟩ := hL y
      by_cases e : cycle_ranking ρ y 0 = fintype_index y
      · have := (h2 e).1; omega
      obtain ⟨s, hs, hs1, hs0⟩ := ih (ρ y) (by have := (h3 e).1; omega)
      exact ⟨s, (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans hs, hs1, hs0.trans h0.symm⟩
  refine ⟨hlt, key, fun y z h => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ := stepwise_additive_walk _ y rfl
  obtain ⟨t, ht, height_eq_one_when_in_ring, height_of_finite_family_nonneg⟩ := stepwise_additive_walk _ z rfl
  obtain rfl : s = t := huniq s t (by rw [hs0, height_of_finite_family_nonneg, h]) (by rw [hs1, height_eq_one_when_in_ring])
  exact hs.trans ht.symm

omit [Fintype X] in
lemma iterate_comp_involutions_neq {μ σ : X → X} (hμ : μ.Involutive) (h_mu_no_fixed : ∀ z, μ z ≠ z) (h_sigma_isometry : ∀ z, σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => h_mu_no_fixed z h.symm
  | one => exact fun z h => h_sigma_isometry z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ', Function.iterate_succ] at h
    simp only [Function.comp_apply] at h
    have h' := congrArg σ (hμ.injective h)
    rw [hσ] at h'
    exact ih (μ (σ z)) (by rw [h', hμ])

def implies_next (μ σ : X → X) (z : X) : F := of_submodule (cycle_ranking (μ ∘ σ) z 0 < cycle_ranking (μ ∘ σ) (μ z) 0)

lemma involution_orbit_count_increment {μ σ : X → X} (hμ : μ.Involutive) (h_mu_no_fixed : ∀ z, μ z ≠ z) (hσ : σ.Involutive) (h_sigma_isometry : ∀ z, σ z ≠ z)
    (z : X) : implies_next μ σ (μ z) = implies_next μ σ z + 1 ∧ implies_next μ σ (σ z) = implies_next μ σ z + 1 := by
  let ρ : Equiv.Perm X := (hσ.toPerm σ).trans (hμ.toPerm μ)
  obtain ⟨-, hiff, eval2_homogeneous_scaling_compatible_embedding_lifting⟩ := perm_cycle_coloring_property ρ
  have hL := (hiff (cycle_ranking ρ)).2 rfl
  change (∀ y, triple_complementary_flag (fintype_index y) (cycle_ranking (μ ∘ σ) (μ (σ y))) (cycle_ranking (μ ∘ σ) y)) at hL
  have inv : ∀ y, cycle_ranking (μ ∘ σ) (μ (σ y)) 0 = cycle_ranking (μ ∘ σ) y 0 := fun y => (hL y).1.symm
  have polynomial_eval_difference_bound : cycle_ranking (μ ∘ σ) z 0 ≠ cycle_ranking (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨k, -, hk⟩ := (eval2_homogeneous_scaling_compatible_embedding_lifting z (μ z) h).exists_pow_eq'
    rw [Equiv.Perm.coe_pow] at hk
    exact iterate_comp_involutions_neq hμ h_mu_no_fixed h_sigma_isometry hσ k z hk
  have e1 : cycle_ranking (μ ∘ σ) (σ z) 0 = cycle_ranking (μ ∘ σ) (μ z) 0 := by rw [← inv (σ z), hσ]
  have e2 := inv z
  simp only [implies_next, hμ z, e1, e2]
  rcases lt_or_gt_of_ne polynomial_eval_difference_bound with h | h
  · rw [positive_eq_one h, negative_eq_zero (lt_asymm h)]; exact ⟨by decide, by decide⟩
  · rw [negative_eq_zero (lt_asymm h), positive_eq_one h]; exact ⟨by decide, by decide⟩

private lemma private_encoding_ternary_comparison {κ : Type} [Nonempty κ] {w e : ℕ} (he : e < 2 ^ w) {a b : (κ → F) → Fin 3 → Fin w → F}
    {c : (κ → F) → F} (ha : ∀ j t, depends_on_single_coord (a · j t)) (hb : ∀ j t, depends_on_single_coord (b · j t)) (hc : depends_on_single_coord c) :
    expressible_by_small_circuit_val (311 * w + 52) fun y => of_submodule ((c y = 1 ↔ fin_function_fin_equiv_combinatorics (a y 0) < e) ∧ fin_function_fin_equiv_combinatorics (a y 0) = fin_function_fin_equiv_combinatorics (b y 0) ∧
      ((c y = 1 → fin_function_fin_equiv_combinatorics (a y 1) = fin_function_fin_equiv_combinatorics (b y 1) + 1 ∧ fin_function_fin_equiv_combinatorics (b y 2) = fin_function_fin_equiv_combinatorics (a y 2) + 1) ∧
        (¬ c y = 1 → fin_function_fin_equiv_combinatorics (a y 0) = e ∧ fin_function_fin_equiv_combinatorics (a y 1) = 0 ∧ fin_function_fin_equiv_combinatorics (b y 2) = 0))) := by
  have lc : ∀ r : F, depends_on_single_coord fun _ : κ → F => r := fun r => ⟨Classical.arbitrary κ, fun _ => r, fun _ => rfl⟩
  have one_point_weighted_sum_probabilistic_independence_bounds : fin_function_fin_equiv_combinatorics (inv_fun_decode w 0) = 0 := binary_inverse_left (by positivity)
  have cons_le_sum_pairs : (0 : F).val = 0 := rfl
  have hv1 : (1 : F).val = 1 := rfl
  have kernel_nonzero_2 : ¬ (0 : F) = 1 := by decide
  have add : ∀ (p q : (κ → F) → Fin w → F) (k : ℕ) (r : F), k < 2 ^ w → (∀ t, depends_on_single_coord (p · t)) → (∀ t, depends_on_single_coord (q · t)) →
      expressible_by_small_circuit_val (6 * w + 1) fun y => of_submodule (fin_function_fin_equiv_combinatorics (p y) = fin_function_fin_equiv_combinatorics (q y) + k + r.val) := fun p q k r hk hp hq =>
    measurable_congr_circuit_complexity_encoding (field_element_equality_decoding w (a := q) (b := fun _ => inv_fun_decode w k) (c := p) (ci := fun _ => r) hq (fun t => lc _) hp (lc r))
      fun y => by rw [binary_inverse_left hk]
  have cmp := h_sum_indicator_eq.vector_comparison_complexity w (a := (a · 0)) (b := fun _ => inv_fun_decode w e) (ci := fun _ => 0) (co := c) (ha 0)
    (fun t => lc _) (lc 0) hc
  have z := fun t => lc (inv_fun_decode w 0 t)
  have h3 := conjunction_measure_additive (add (a · 1) (b · 1) 0 1 (by positivity) (ha 1) (hb 1))
    (add (b · 2) (a · 2) 0 1 (by positivity) (hb 2) (ha 2))
  have h4 := conjunction_measure_additive (add (a · 0) (fun _ => inv_fun_decode w 0) e 0 he (ha 0) z)
    (conjunction_measure_additive (add (a · 1) (fun _ => inv_fun_decode w 0) 0 0 (by positivity) (ha 1) z)
      (add (b · 2) (fun _ => inv_fun_decode w 0) 0 0 (by positivity) (hb 2) z))
  have hif := ite_complexity_bound_circuit_complexity_encoding hc h3 h4
  simp only [ite_indicator_decomposition] at hif
  have h0 := add (a · 0) (b · 0) 0 0 (by positivity) (ha 0) (hb 0)
  refine degree_monotone_circuit_complexity_encoding (measurable_congr_circuit_complexity_encoding (conjunction_measure_additive cmp (conjunction_measure_additive h0 hif)) fun y => prop_to_field_indicator_iff ?_) (by omega)
  simp only [binary_inverse_left he, one_point_weighted_sum_probabilistic_independence_bounds, cons_le_sum_pairs, hv1, kernel_nonzero_2, and_false, or_false, Nat.add_zero, Nat.zero_add]

lemma comparison_encoding_with_400w [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w → F} (ha : ∀ i, depends_on_single_coord (a · i))
    (hb : ∀ i, depends_on_single_coord (b · i)) : expressible_by_small_circuit_val (400 * (w + 1)) fun x =>
      of_submodule (triple_complementary_flag e (fun i => fin_function_fin_equiv_combinatorics fun t => b x (i, t)) fun i => fin_function_fin_equiv_combinatorics fun t => a x (i, t)) := by
  have lit : ∀ {g : (ι → F) → F}, depends_on_single_coord g → depends_on_single_coord fun y : ι ⊕ Unit → F => g fun i => y (.inl i) := fun {g} hg => by
    obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have hc : depends_on_single_coord fun y : ι ⊕ Unit → F => y (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  refine degree_monotone_circuit_complexity_encoding (sum_elimination_measure (private_encoding_ternary_comparison he (a := fun y j t => a (fun i => y (.inl i)) (j, t))
    (b := fun y j t => b (fun i => y (.inl i)) (j, t)) (fun j t => lit (ha (j, t))) (fun j t => lit (hb (j, t))) hc)
    (fun x _ => of_submodule (fin_function_fin_equiv_combinatorics (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp only [Fintype.card_unit]; omega)
  have hu : ∀ v : F, u = (fun _ => v) ↔ u () = v := fun v => ⟨fun h => h ▸ rfl, fun h => funext fun _ => h⟩
  simp only [Sum.elim_inl, Sum.elim_inr, triple_complementary_flag, hu]
  generalize fin_function_fin_equiv_combinatorics (fun t => a x (0, t)) = polynomial_coefficients_and_size
  generalize fin_function_fin_equiv_combinatorics (fun t => a x (1, t)) = A1
  generalize fin_function_fin_equiv_combinatorics (fun t => a x (2, t)) = A2
  generalize fin_function_fin_equiv_combinatorics (fun t => b x (0, t)) = valuation_maximal_ideal_adjoin
  generalize fin_function_fin_equiv_combinatorics (fun t => b x (1, t)) = sl2_triple_module_conversion
  generalize fin_function_fin_equiv_combinatorics (fun t => b x (2, t)) = etale_lifting
  rcases binary_field_element_circuit_complexity_encoding_3 (u ()) with h | h <;> by_cases hlt : polynomial_coefficients_and_size < e <;> simp [h, hlt, of_submodule] <;> omega

private lemma private_involution_orbit_encoding_equivalence {w : ℕ} (hX : card X < 2 ^ w) {μ σ : X → X} (hμ : μ.Involutive) (hσ : σ.Involutive)
    (o : X → F) (b : Fin 3 × X × Fin 3 × Fin w → F) :
    (((∀ z, (fun q : Fin 3 × Fin w => b (1, z, q.1, q.2)) = fun q => b (0, μ z, q.1, q.2)) ∧
        ∀ z, (fun q : Fin 3 × Fin w => b (2, z, q.1, q.2)) = fun q => b (1, σ z, q.1, q.2)) ∧
      ∀ j, triple_complementary_flag (fintype_index j) (fun i => fin_function_fin_equiv_combinatorics fun t => b (2, j, i, t)) (fun i => fin_function_fin_equiv_combinatorics fun t => b (0, j, i, t)) ∧
        (o j = 1 ↔ (fin_function_fin_equiv_combinatorics fun t => b (0, j, 0, t)) < (fin_function_fin_equiv_combinatorics fun t => b (1, j, 0, t)) ∨
          (fin_function_fin_equiv_combinatorics fun t => b (0, j, 0, t)) = (fin_function_fin_equiv_combinatorics fun t => b (1, j, 0, t)) ∧ (0 : F) = 1)) ↔
      (b = fun q => inv_fun_decode w (cycle_ranking (μ ∘ σ) (![q.2.1, μ q.2.1, μ (σ q.2.1)] q.1) q.2.2.1) q.2.2.2) ∧
        ∀ z, o z = implies_next μ σ z := by
  obtain ⟨hlt, hiff, -⟩ := perm_cycle_coloring_property ((hσ.toPerm σ).trans (hμ.toPerm μ))
  change ∀ y i, cycle_ranking (μ ∘ σ) y i < card X at hlt
  change ∀ c : X → Fin 3 → ℕ, (∀ y, triple_complementary_flag (fintype_index y) (c (μ (σ y))) (c y)) ↔ c = cycle_ranking (μ ∘ σ) at hiff
  have kernel_nonzero_2 : ¬ (0 : F) = 1 := by decide
  have hne' : ¬ (1 : F) = 0 := by decide
  have boolean_component_weight : ∀ y i, (fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) y i) t) = cycle_ranking (μ ∘ σ) y i :=
    fun y i => binary_inverse_left ((hlt y i).trans hX)
  have ho : ∀ z, (o z = 1 ↔ cycle_ranking (μ ∘ σ) z 0 < cycle_ranking (μ ∘ σ) (μ z) 0) ↔ o z = implies_next μ σ z := by
    intro z
    unfold implies_next
    rcases binary_field_element_circuit_complexity_encoding_3 (o z) with h | h <;> by_cases c : cycle_ranking (μ ∘ σ) z 0 < cycle_ranking (μ ∘ σ) (μ z) 0 <;> simp [h, c, of_submodule, kernel_nonzero_2, hne']
  constructor
  · rintro ⟨⟨f1, f2⟩, local_ring_lift_condition⟩
    have e1 : ∀ z i t, b (1, z, i, t) = b (0, μ z, i, t) := fun z i t => congrFun (f1 z) (i, t)
    have e2 : ∀ z i t, b (2, z, i, t) = b (0, μ (σ z), i, t) :=
      fun z i t => (congrFun (f2 z) (i, t)).trans (e1 _ _ _)
    have hN : (fun z i => fin_function_fin_equiv_combinatorics fun t => b (0, z, i, t)) = cycle_ranking (μ ∘ σ) :=
      (hiff _).1 fun y => by simpa only [e2] using (local_ring_lift_condition y).1
    have h0 : ∀ z i, (fun t => b (0, z, i, t)) = inv_fun_decode w (cycle_ranking (μ ∘ σ) z i) :=
      fun z i => encode_injective_circuit_complexity_encoding_4 (congrFun (congrFun hN z) i)
    refine ⟨funext fun ⟨k, z, i, t⟩ => ?_, fun z => (ho z).1 ?_⟩
    · fin_cases k
      · exact congrFun (h0 z i) t
      · exact (e1 z i t).trans (congrFun (h0 _ i) t)
      · exact (e2 z i t).trans (congrFun (h0 _ i) t)
    · have := (local_ring_lift_condition z).2
      simp only [e1, congrFun (congrFun hN z) 0, congrFun (congrFun hN (μ z)) 0, kernel_nonzero_2, and_false, or_false] at this
      exact this
  · rintro ⟨rfl, ho'⟩
    refine ⟨⟨fun z => rfl, fun z => rfl⟩, fun j => ⟨?_, ?_⟩⟩
    · show triple_complementary_flag (fintype_index j) (fun i => fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) (μ (σ j)) i) t)
        (fun i => fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) j i) t)
      simp only [boolean_component_weight]
      exact (hiff _).2 rfl j
    · show o j = 1 ↔ (fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) j 0) t) < (fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) (μ j) 0) t) ∨
        (fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) j 0) t) = (fin_function_fin_equiv_combinatorics fun t => inv_fun_decode w (cycle_ranking (μ ∘ σ) (μ j) 0) t) ∧ (0 : F) = 1
      simp only [boolean_component_weight, kernel_nonzero_2, and_false, or_false]
      exact (ho j).2 (ho' j)

lemma uniform_orbit_count_encoding [Fintype coproduct_type] [Fintype has_unit_determinant_submatrix] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → coproduct_type → F}
    {S : (ι → F) → X → has_unit_determinant_submatrix → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, depends_on_single_coord (T · z k)) (hS : ∀ z k, depends_on_single_coord (S · z k))
    (hr : ∀ z, depends_on_single_coord (r · z)) (hr' : ∀ z, depends_on_single_coord (r' · z)) (ho : ∀ z, depends_on_single_coord (o · z)) (μ σ : (ι → F) → X → X) :
    matroid_structure_entropy_decomposition_determinant_4 (fun x => involution_properties (T x) (r x) (μ x) ∧ involution_properties (S x) (r' x) (σ x))
      (20000 * card X * (card coproduct_type + card has_unit_determinant_submatrix + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z = implies_next (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with hXe | h_n_plus_one_x_lt_one
  · exact matroid_structure_entropy_decomposition_determinant_4.mono (matroid_structure_entropy_decomposition_determinant_4.intro_2 (universal_quantifier_measure_bound (s := 0) (p := fun z x => o x z = implies_next (μ x) (σ x) z) fun z => isEmptyElim z)
      fun _ _ => Iff.rfl) (by simp) (fun _ _ => trivial) fun _ _ => Iff.rfl
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · have := Fintype.card_pos (α := X); rw [pow_zero] at hX; omega
    · exact h
  have hB : Nonempty (ι ⊕ Fin 3 × X × Fin 3 × Fin w) := ⟨.inr (0, Classical.arbitrary X, 0, ⟨0, hw⟩)⟩
  have lit : ∀ {g : (ι → F) → F}, depends_on_single_coord g → depends_on_single_coord fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => g fun i => y (.inl i) :=
    fun {g} hg => by obtain ⟨i, φ, h⟩ := hg; exact ⟨.inl i, φ, fun y => h _⟩
  have lb : ∀ q, depends_on_single_coord fun y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => y (.inr q) := fun q => ⟨.inr q, id, fun _ => rfl⟩
  have lc : ∀ c : F, depends_on_single_coord fun _ : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F => c :=
    fun c => ⟨Classical.arbitrary _, fun _ => c, fun _ => rfl⟩
  have H1 := oracle_bound hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => T fun i => y (.inl i)) (r := fun y => r fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (0, z, q.1, q.2))) (o := fun y z q => y (.inr (1, z, q.1, q.2)))
    (fun z k => lit (hT z k)) (fun z => lit (hr z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => μ fun i => y (.inl i)
  have H2 := oracle_bound hX.le (T := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) => S fun i => y (.inl i)) (r := fun y => r' fun i => y (.inl i))
    (v := fun y z (q : Fin 3 × Fin w) => y (.inr (1, z, q.1, q.2))) (o := fun y z q => y (.inr (2, z, q.1, q.2)))
    (fun z k => lit (hS z k)) (fun z => lit (hr' z)) (fun _ _ => lb _) (fun _ _ => lb _) fun y => σ fun i => y (.inl i)
  have ideal_generation_bounds := universal_quantifier_measure_bound fun z => conjunction_measure_additive (comparison_encoding_with_400w ((lt_card z).trans hX) (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) q => y (.inr (0, z, q.1, q.2)))
    (b := fun y q => y (.inr (2, z, q.1, q.2))) (fun _ => lb _) (fun _ => lb _))
    (h_sum_indicator_eq.vector_comparison_complexity w (a := fun (y : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) t => y (.inr (0, z, 0, t))) (b := fun y t => y (.inr (1, z, 0, t)))
      (ci := fun _ => 0) (co := fun y => o (fun i => y (.inl i)) z) (fun _ => lb _) (fun _ => lb _) (lc 0) (lit (ho z)))
  have H := matroid_structure_entropy_decomposition_determinant_4.and_complexity (P := fun y => involution_properties (T fun i => y (.inl i)) (r fun i => y (.inl i)) (μ fun i => y (.inl i)) ∧
      involution_properties (S fun i => y (.inl i)) (r' fun i => y (.inl i)) (σ fun i => y (.inl i)))
    (matroid_structure_entropy_decomposition_determinant_4.and_complexity (matroid_structure_entropy_decomposition_determinant_4.mono H1 le_rfl (fun _ h => h.1) fun _ _ => Iff.rfl) (matroid_structure_entropy_decomposition_determinant_4.mono H2 le_rfl (fun _ h => h.1.2) fun _ _ => Iff.rfl))
    (matroid_structure_entropy_decomposition_determinant_4.intro_2 ideal_generation_bounds fun _ _ => Iff.rfl)
  refine matroid_structure_entropy_decomposition_determinant_4.mono (matroid_structure_entropy_decomposition_determinant_4.elim H (fun x q => inv_fun_decode w (cycle_ranking (μ x ∘ σ x) (![q.2.1, μ x q.2.1, μ x (σ x q.2.1)] q.1) q.2.2.1) q.2.2.2)
    ?_) ?_ (fun _ h => h) fun _ _ => Iff.rfl
  · intro x b hP
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact private_involution_orbit_encoding_equivalence hX (fun z => hP.1.phi_involutive z) (fun z => hP.2.phi_involutive z) (o x) b
  · simp only [Fintype.card_prod, Fintype.card_fin]
    have h1 : 1 ≤ (w + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
    have key : card X * (414 * w + 401) ≤ card X * (w + 2) ^ 2 * (8000 * w + 12000) := by
      calc card X * (414 * w + 401) ≤ card X * 1 * (8000 * w + 12000) := by rw [mul_one]; gcongr <;> omega
        _ ≤ _ := by gcongr
    nlinarith [key, Nat.zero_le (card X * (w + 2) ^ 2 * card coproduct_type), Nat.zero_le (card X * (w + 2) ^ 2 * card has_unit_determinant_submatrix)]

end
end entropy_decomposition_determinant.circuit_complexity_encoding.galois_l_function
