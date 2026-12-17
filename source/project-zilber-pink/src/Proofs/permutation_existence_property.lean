module

public import Proofs.lex_grid_slice_function

@[expose] public section

namespace entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord approx_norm inv_fun_decode binary_inverse_left encoding_bounded_by_power encoding_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.multiplicative_map_preserves_nilpotent

def permutation_existence_property (N v h s a : ℕ) {X : Type} (P : (X → F) → p_adic_condition) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv]
    (period_domain_implies_product_expansion : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, good_tuple_structure_polynomial_representation_and_determinant_solvers (fun p => approx_norm fun b => x (p, period_domain_implies_product_expansion b)) (σ x)) ∧ bounded_decomposition_with_constraint s a (perm_2 σ) P

lemma permutation_property_instance {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    permutation_existence_property N v h (N * (5 * (h + τ) + 3)) (N * τ)
      (e7_structure (J := Fin (2 * N)) (hensel_lift_structure := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ period_domain_implies_product_expansion hI boolean_component_weight => permutation_existence_with_bound period_domain_implies_product_expansion hI hN boolean_component_weight

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → p_adic_condition}
  {P₂ : (X₂ → F) → p_adic_condition}

def perm_extension_via_lex (σ : (transcendental_witness (2 ^ h + B) β × strong_valuation_condition L h Kv → F) → Equiv.Perm (transcendental_witness (2 ^ h + B) β))
    (x : separating_model_data G B β × strong_valuation_condition L h Kv → F) (y : separating_model_data G (2 ^ h + B) β × strong_valuation_condition L h Kv) : F :=
  perm_2 σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def flatten_indexed_function {W : Type} (a : separating_model_data G B β × W → F) (z : shift_le_out G B × Fin (β + 1) × W) : F :=
  a (toLex (z.1, z.2.1), z.2.2)

def permuted_evaluation {W : Type} (π : (shift_le_out G B × Fin (β + 1) × W → F) → Equiv.Perm (shift_le_out G B))
    (a : separating_model_data G B β × W → F)
    (y : separating_model_data G B β × W) : F := perm_2 π (flatten_indexed_function a) (y.1.1, y.1.2, y.2)

lemma perm_extends_scaled_indices {σ : (transcendental_witness (2 ^ h + B) β × strong_valuation_condition L h Kv → F) → Equiv.Perm (transcendental_witness (2 ^ h + B) β)}
    (H : bounded_decomposition_with_constraint s₁ a₁ (perm_2 σ) P₁) :
    bounded_decomposition_with_constraint ((G + 1) * s₁) ((G + 1) * a₁) (perm_extension_via_lex (G := G) σ) (finite_product_over_index (Fin (G + 1)) P₁) := by
  refine ((H.height_prod_le (Fin (G + 1))).comp (fun x q => q.2.elim (ext (fun i => x (.inl i)) q.1)
    fun p => x (.inr (toLex (toLex (q.1, p.1.1), p.1.2), p.2))) ?_).congr (fun x => ?_)
    |>.mono (by simp) (by simp)
  · rintro ⟨g, y | p⟩
    exacts [(ext_well_defined g y).project_all _, .projection_2 _]
  simp only [finite_product_over_index, indicator_prod_eq_forall]
  exact prop_to_field_indicator_iff ⟨fun h g => funext fun k => congrFun h _,
    fun h => funext fun y => congrFun (h y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma perm_property_preserved_under_map {W : Type} {π : (shift_le_out G B × Fin (β + 1) × W → F) → Equiv.Perm (shift_le_out G B)}
    (H : bounded_decomposition_with_constraint s₂ a₂ (perm_2 π) P₂) : bounded_decomposition_with_constraint s₂ a₂ (permuted_evaluation π) P₂ :=
  (H.comp (fun x => x ∘ Sum.map (fun z => (toLex (z.1, z.2.1), z.2.2))
    fun z => (toLex (z.1, z.2.1), z.2.2)) fun _ => .projection_2 _).congr fun x =>
    prop_to_field_indicator_iff ⟨fun h => funext fun k => congrFun h _,
      fun h => funext fun y => congrFun h (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma product_type_cardinality_bound (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (separating_model_data G B β × strong_valuation_condition L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_option]
  gcongr <;> omega

lemma crt_map_modular_lift_approximations (H₁ : permutation_existence_property (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : permutation_existence_property ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (separating_model_data G B β × strong_valuation_condition L h Kv → F) → p_adic_condition,
      vp_decomposition (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (finite_product_over_index (Fin r) (pair_height_add (finite_product_over_index (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, weight_split_data (r ≤ ·.1.1) x.curry → Φ x = lift_equiv (compatible_complex_real_algebra_structure x.curry) := by
  induction r with
  | zero =>
    intro _ B hB
    obtain ⟨Φ, p, sg, e⟩ := existence_of_decider (I := separating_model_data G B β) (hensel_lift_structure := Fin L × Fin h) (Kv := Kv)
    refine ⟨Φ, (vp_decomposition.of_exists_and_bound p sg fun _ => Fin.prod_univ_zero _).mono ?_ (Nat.zero_le _),
      fun x hx => e x (by simpa using hx)⟩
    have := product_type_cardinality_bound (G := G) (β := β) hb (by omega : B + 1 ≤ n)
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_option] at this ⊢
    linarith
  | succ r ih =>
    intro hr B hB
    have hB' : 2 ^ h + B + 1 + r * 2 ^ h ≤ n := by linarith
    obtain ⟨Φ, hL, hΦ⟩ := ih (by omega) _ hB'
    obtain ⟨σ, hs, hσ⟩ := H₁ (transcendental_witness (2 ^ h + B) β) (strong_valuation_condition L h Kv) (fun c => .inl (⟨r, hr⟩, c))
      (by simp; first | omega | (gcongr <;> omega)) (by simp; omega)
    obtain ⟨π, hp, hπ⟩ := H₂ (shift_le_out G (2 ^ h + B)) (Fin (β + 1) × strong_valuation_condition L h Kv)
      (fun c => (.last β, .inl (⟨r, hr⟩, c))) (by simp; first | omega | (gcongr <;> omega))
      (by simp; first | omega | (gcongr <;> omega))
    refine ⟨_, ((perm_extends_scaled_indices (G := G) hσ).use ((perm_property_preserved_under_map hπ).use hL)).shift_associativity.primrec_fin_cons.mono
      (by linarith)
      (by linarith [product_type_cardinality_bound (G := G) (B := 2 ^ h + B) (β := β) (n := n) hb (by omega)]),
      fun x hx => ?_⟩
    have P : frobenius_structure ⟨r, hr⟩ x (fun g => σ (ext x g))
      (fun u i => (perm_extension_via_lex σ x).curry (toLex (u, i))) (π (flatten_indexed_function (perm_extension_via_lex σ x))) :=
      ⟨fun g => hs (ext x g), fun _ _ _ => rfl, hp (flatten_indexed_function (perm_extension_via_lex σ x))⟩
    exact (hΦ (permuted_evaluation π (perm_extension_via_lex σ x)) (P.spec.2 hx)).trans (prop_to_field_indicator_iff P.spec.1)

variable {J hensel_lift_structure : Type} [Fintype J] [Fintype hensel_lift_structure]

def conditional_field_construction (f : separating_model_data G B β → Option J) (f' : Fin L × Fin h → Option hensel_lift_structure)
    (x : J × (hensel_lift_structure ⊕ Kv) ⊕ Unit → F)
    (y : separating_model_data G B β × strong_valuation_condition L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma conditional_construction_satisfies_property (f : separating_model_data G B β → Option J) (f' : Fin L × Fin h → Option hensel_lift_structure)
    (y : separating_model_data G B β × strong_valuation_condition L h Kv) :
    depends_on_single_coord (conditional_field_construction f f' · y) := by
  obtain ⟨p, t | _ | k⟩ := y <;> simp only [conditional_field_construction, Sum.elim_inl, Sum.elim_inr] <;> cases f p <;>
    try cases f' t
  all_goals first | exact .const 0 | exact .const 1 | exact .projection_2 _

lemma curry_reconstruction_identity {f : separating_model_data G B β → Option J} {f' : Fin L × Fin h → Option hensel_lift_structure}
    (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (hensel_lift_structure ⊕ Kv) → F) :
    lift_equiv (compatible_complex_real_algebra_structure (conditional_field_construction f f' (Sum.elim x 0)).curry) = invariant_function_structure x := by
  refine prop_to_field_indicator_iff ⟨fun H i j e k => ?_, fun H p q hp hq e k => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    simpa [conditional_field_construction, hp, hq] using H p q (by simp [conditional_field_construction, hp]) (by simp [conditional_field_construction, hq])
      (fun t => by simp [conditional_field_construction, hp, hq, e]) (some k)
  rcases hi : f p with _ | i <;> rcases hj : f q with _ | j <;> simp [conditional_field_construction, hi, hj] at hp hq ⊢
  rcases k with _ | k
  · rfl
  refine H i j (fun t => ?_) k
  obtain ⟨u, hu⟩ := hf' (some t)
  simpa [conditional_field_construction, hi, hj, hu] using e u

lemma main_encoding_existence_with_cardinality (H₁ : permutation_existence_property (n * (β + 1)) b h s₁ a₁ P₁)
    (H₂ : permutation_existence_property ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (left_kernel_of_one_minus_eps : card J ≤ (G + 1) * (B + 1) * (β + 1)) (boolean_component_weight : card hensel_lift_structure + 1 ≤ L * h)
    (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    vp_decomposition (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂)))
      (invariant_function_structure (J := J) (hensel_lift_structure := hensel_lift_structure) (Kv := Kv))
      (finite_product_over_index (Fin L) (pair_height_add (finite_product_over_index (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, hL, hΦ⟩ := crt_map_modular_lift_approximations H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := separating_model_data G B β)
    (by simpa using left_kernel_of_one_minus_eps)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option hensel_lift_structure) (β := Fin L × Fin h)
    (by simpa using boolean_component_weight)
  exact (hL.vp_decomposition_add_unit (conditional_field_construction (Function.partialInv e) (Function.invFun e'))
    (conditional_construction_satisfies_property _ _)).congr fun x => ((hΦ _ fun _ _ _ _ _ _ _ _ _ t ht =>
      (Nat.not_le.2 t.1.2 ht).elim).trans (curry_reconstruction_identity (fun j => ⟨e j, Function.partialInv_left
        e.injective j⟩) (Function.invFun_surjective e'.injective) x)).symm

end
end entropy_decomposition_determinant.circuit_complexity_encoding.permutation_extension
