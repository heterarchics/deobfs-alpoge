module

public import Proofs.lex_product_slice_function

@[expose] public section

namespace entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
open Finset sorting_network_permutation_bounds Classical
open cone_color_count (bool_vec)
open W (F)
open Comp (depends_on_single_coord fin_function_fin_equiv_combinatorics inv_fun_decode encode_decode_roundtrip_combinatorics encode_lt_two_pow encode_injective_combinatorics encode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.nil_list

def multivariate_permutation_property_def (N v h s a : ℕ) {X : Type} (P : (X → F) → weight_data) : Prop :=
  ∀ (I Kv : Type) [Fintype I] [LinearOrder I] [Fintype Kv] [Nonempty I] [Nonempty Kv] (span_decomposition_modular : Fin h → Kv),
    card I ≤ N → card Kv ≤ v → ∃ σ : (I × Kv → F) → Equiv.Perm I,
      (∀ x, valuation_compatible_data (fun p => fin_function_fin_equiv_combinatorics fun b => x (p, span_decomposition_modular b)) (σ x)) ∧ bounded_decomposition_with_constraint s a (bounded_equiv σ) P

lemma permutation_property_bound {N τ : ℕ} (v h : ℕ) (hN : N ≤ 2 ^ τ) :
    multivariate_permutation_property_def N v h (N * (5 * (h + τ) + 3)) (N * τ) (homogeneous_prime_annihilator (J := Fin (2 * N)) (coproduct_type := Fin τ) (Kv := Fin v)) :=
  fun _ _ _ _ _ _ _ span_decomposition_modular hI ratio_le_sum_cross => permutation_existence_with_bounded_decomposition span_decomposition_modular hI hN ratio_le_sum_cross

variable {G B β L h n b s₁ a₁ s₂ a₂ : ℕ} {Kv X₁ X₂ : Type} {P₁ : (X₁ → F) → weight_data} {P₂ : (X₂ → F) → weight_data}

def perm_extension_via_lex (σ : (place_type_measure_minkowski_constructions (2 ^ h + B) β × grid_or_option_type L h Kv → F) → Equiv.Perm (place_type_measure_minkowski_constructions (2 ^ h + B) β))
    (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) (y : extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β × grid_or_option_type L h Kv) : F :=
  bounded_equiv σ (ext x y.1.1.1) (toLex (y.1.1.2, y.1.2), y.2)

def flatten_triple_indexed_function {W : Type} (a : extended_index_type_sieve_bilinear_intersection_axioms G B β × W → F) (z : bounded_by_m G B × Fin (β + 1) × W) : F := a (toLex (z.1, z.2.1), z.2.2)

def perm_composition_via_flattened {W : Type} (π : (bounded_by_m G B × Fin (β + 1) × W → F) → Equiv.Perm (bounded_by_m G B)) (a : extended_index_type_sieve_bilinear_intersection_axioms G B β × W → F)
    (y : extended_index_type_sieve_bilinear_intersection_axioms G B β × W) : F := bounded_equiv π (flatten_triple_indexed_function a) (y.1.1, y.1.2, y.2)

lemma perm_property_lifted_to_extended_index {σ : (place_type_measure_minkowski_constructions (2 ^ h + B) β × grid_or_option_type L h Kv → F) → Equiv.Perm (place_type_measure_minkowski_constructions (2 ^ h + B) β)}
    (H : bounded_decomposition_with_constraint s₁ a₁ (bounded_equiv σ) P₁) :
    bounded_decomposition_with_constraint ((G + 1) * s₁) ((G + 1) * a₁) (perm_extension_via_lex (G := G) σ) (finite_product_over_index (Fin (G + 1)) P₁) := by
  refine (((bounded_decomposition.prod_2 (Fin (G + 1)) H).mono (by simp) (by simp)).comp
    (fun (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv ⊕ extended_index_type_sieve_bilinear_intersection_axioms G (2 ^ h + B) β × grid_or_option_type L h Kv → F) k =>
      k.2.elim (ext (fun i => x (.inl i)) k.1) fun i => x (.inr (toLex (toLex (k.1, i.1.1), i.1.2), i.2))) ?_).congr
    fun x => ?_
  · rintro ⟨g, i | i⟩
    exacts [(ext_preserves_property_permutation_extension g i).multi_poly_index_map Sum.inl, .G_base_variable _]
  · simp only [finite_product_over_index, prod_ite_eq_ite_all, funext_iff, Sum.elim_inl, Sum.elim_inr]
    exact prop_to_field_indicator_iff ⟨fun H g i => H (toLex (toLex (g, i.1.1), i.1.2), i.2),
      fun H y => H y.1.1.1 (toLex (y.1.1.2, y.1.2), y.2)⟩

lemma perm_property_invariant_under_reindexing {W : Type} {π : (bounded_by_m G B × Fin (β + 1) × W → F) → Equiv.Perm (bounded_by_m G B)}
    (H : bounded_decomposition_with_constraint s₂ a₂ (bounded_equiv π) P₂) : bounded_decomposition_with_constraint s₂ a₂ (perm_composition_via_flattened π) P₂ := by
  refine (bounded_decomposition.comp H (fun (x : extended_index_type_sieve_bilinear_intersection_axioms G B β × W ⊕ extended_index_type_sieve_bilinear_intersection_axioms G B β × W → F) k =>
    x (k.map (fun z => (toLex (z.1, z.2.1), z.2.2)) fun z => (toLex (z.1, z.2.1), z.2.2))) fun _ => .G_base_variable _).congr
    fun x => ?_
  simp only [funext_iff, Sum.map_inl, Sum.map_inr]
  exact prop_to_field_indicator_iff ⟨fun H z => H (toLex (z.1, z.2.1), z.2.2), fun H y => H (y.1.1, y.1.2, y.2)⟩

variable [Fintype Kv]

lemma cardinality_bound_product_type (hb : L * h + card Kv + 1 ≤ b) (hB : B + 1 ≤ n) :
    card (extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv) ≤ (G + 1) * n * (β + 1) * b := by
  simp only [Fintype.card_prod, Fintype.card_lex, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
  gcongr
  omega

lemma combined_permutation_property_existence (H₁ : multivariate_permutation_property_def (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : multivariate_permutation_property_def ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (hb : L * h + card Kv + 1 ≤ b) (r : ℕ) : r ≤ L → ∀ B, B + 1 + r * 2 ^ h ≤ n →
    ∃ Φ : (extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv → F) → weight_data,
      bounded_decomposition (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + r * ((G + 1) * s₁ + s₂))
        (r * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) Φ
        (finite_product_over_index (Fin r) (computable_pair_computable_function_closure_5_2 (finite_product_over_index (Fin (G + 1)) P₁) P₂)) ∧
      ∀ x, auxiliary_data_transcendence_bounded_freeness (r ≤ ·.1.1) x.curry → Φ x = is_unit_of_is_unit_submodule (compatible_complex_real_algebra_structure x.curry) := by
  induction r with
  | zero =>
    intro _ B l
    obtain ⟨Φ, h1, h2, h3⟩ := bounded_extensionality_main (I := extended_index_type_sieve_bilinear_intersection_axioms G B β) (coproduct_type := Fin L × Fin h) (Kv := Kv)
    have := cardinality_bound_product_type (G := G) (β := β) hb (show B + 1 ≤ n by omega)
    have e : card (extended_index_type_sieve_bilinear_intersection_axioms G B β) * (card (Fin L × Fin h) + card Kv + 1) = card (extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv) := by
      rw [Fintype.card_prod (extended_index_type_sieve_bilinear_intersection_axioms G B β), Fintype.card_sum, Fintype.card_option, add_assoc]
    exact ⟨Φ, (bounded_decomposition.of_le_pow_two h1 h2 fun _ => by simp [finite_product_over_index]).mono (by omega) (Nat.zero_le _), by simpa using h3⟩
  | succ r ih =>
    intro l B hB
    rw [add_one_mul] at hB
    obtain ⟨Φ, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := ih (by omega) (2 ^ h + B) (by omega)
    obtain ⟨σ, s1, s2⟩ := H₁ (place_type_measure_minkowski_constructions (2 ^ h + B) β) (grid_or_option_type L h Kv) (fun b => .inl (⟨r, l⟩, b))
      (by simp; omega) (by simp; omega)
    obtain ⟨π, p1, p2⟩ := H₂ (bounded_by_m G (2 ^ h + B)) (Fin (β + 1) × grid_or_option_type L h Kv) (fun b => (.last β, .inl (⟨r, l⟩, b)))
      (by simp; omega) (by simp; omega)
    have c := cardinality_bound_product_type (G := G) (β := β) hb (show 2 ^ h + B + 1 ≤ n by omega)
    refine ⟨_, ((perm_property_lifted_to_extended_index s2).use ((perm_property_invariant_under_reindexing p2).use choice_I2_lower_bound)).shift_assoc.primrec_fin_cons.mono (by linarith) (by linarith),
      fun x hx => ?_⟩
    have P : spec_structure_permutation_extension ⟨r, l⟩ x (fun g => σ (ext x g)) (fun u i t => perm_extension_via_lex σ x (toLex (u, i), t))
        (π (flatten_triple_indexed_function (perm_extension_via_lex σ x))) :=
      ⟨fun g => s1 _, fun _ _ _ => rfl, p1 (flatten_triple_indexed_function (perm_extension_via_lex σ x))⟩
    exact (choice_alpha_exponential_bound (perm_composition_via_flattened π (perm_extension_via_lex σ x)) (P.spec.2 hx)).trans (prop_to_field_indicator_iff P.spec.1)

variable {J coproduct_type : Type} [Fintype J] [Fintype coproduct_type]

def pair_elimination_map (f : extended_index_type_sieve_bilinear_intersection_axioms G B β → Option J) (f' : Fin L × Fin h → Option coproduct_type) (x : J × (coproduct_type ⊕ Kv) ⊕ Unit → F)
    (y : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv) : F :=
  (f y.1).elim 0 fun j => y.2.elim (fun t => (f' t).elim 0 fun t => x (.inl (j, .inl t)))
    fun k => k.elim 1 fun k => x (.inl (j, .inr k))

lemma pair_elimination_map_depends_on_single_coord (f : extended_index_type_sieve_bilinear_intersection_axioms G B β → Option J) (f' : Fin L × Fin h → Option coproduct_type) (y : extended_index_type_sieve_bilinear_intersection_axioms G B β × grid_or_option_type L h Kv) :
    depends_on_single_coord (pair_elimination_map f f' · y) := by
  obtain ⟨p, t⟩ := y
  unfold pair_elimination_map
  dsimp only
  cases f p
  · exact .const _
  rcases t with t | _ | k
  · dsimp only [Sum.elim_inl, Option.elim_some]
    cases f' t
    exacts [.const _, .G_base_variable _]
  exacts [.const _, .G_base_variable _]

lemma curry_surjective_composition {f : extended_index_type_sieve_bilinear_intersection_axioms G B β → Option J} {f' : Fin L × Fin h → Option coproduct_type} (hf : ∀ j, ∃ p, f p = some j)
    (hf' : f'.Surjective) (x : J × (coproduct_type ⊕ Kv) → F) : is_unit_of_is_unit_submodule (compatible_complex_real_algebra_structure (pair_elimination_map f f' (Sum.elim x 0)).curry) = valid_construction x := by
  have tag : ∀ i j, (∀ t, ((f' t).elim 0 fun t => x (i, .inl t)) = (f' t).elim 0 fun t => x (j, .inl t)) ↔
      ∀ t, x (i, .inl t) = x (j, .inl t) := fun i j => by
    rw [← hf'.forall (p := fun t => (t.elim 0 fun t => x (i, .inl t)) = t.elim 0 fun t => x (j, .inl t))]
    simp [Option.forall]
  refine prop_to_field_indicator_iff ⟨fun H i j e k => ?_, fun H p q => ?_⟩
  · obtain ⟨p, hp⟩ := hf i
    obtain ⟨q, hq⟩ := hf j
    have := H p q
    simp only [Function.curry, pair_elimination_map, hp, hq, Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr,
      tag] at this
    exact this trivial trivial e (some k)
  · simp only [Function.curry, pair_elimination_map]
    rcases f p with _ | i
    · simp
    rcases f q with _ | j
    · simp
    simp only [Option.elim_some, Option.elim_none, Sum.elim_inl, Sum.elim_inr, tag, Option.forall, true_and]
    exact fun _ _ => H i j

lemma main_combinatorial_bound_permutation_extension (H₁ : multivariate_permutation_property_def (n * (β + 1)) b h s₁ a₁ P₁) (H₂ : multivariate_permutation_property_def ((G + 1) * n) ((β + 1) * b) h s₂ a₂ P₂)
    (left_kernel_of_one_minus_eps : card J ≤ (G + 1) * (B + 1) * (β + 1)) (ratio_le_sum_cross : card coproduct_type + 1 ≤ L * h) (hb : L * h + card Kv + 1 ≤ b)
    (hn : B + 1 + L * 2 ^ h ≤ n) :
    bounded_decomposition (1 + (10 ^ 7 * ((G + 1) * n * (β + 1) * b) + L * ((G + 1) * s₁ + s₂)))
      (1 + L * (2 * ((G + 1) * n * (β + 1) * b) + ((G + 1) * a₁ + a₂))) (valid_construction (J := J) (coproduct_type := coproduct_type) (Kv := Kv))
      (finite_product_over_index (Fin L) (computable_pair_computable_function_closure_5_2 (finite_product_over_index (Fin (G + 1)) P₁) P₂)) := by
  obtain ⟨Φ, choice_I2_lower_bound, choice_alpha_exponential_bound⟩ := combined_permutation_property_existence (Kv := Kv) H₁ H₂ hb L le_rfl B hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := J) (β := extended_index_type_sieve_bilinear_intersection_axioms G B β) (by simpa using left_kernel_of_one_minus_eps)
  obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Option coproduct_type) (β := Fin L × Fin h) (by simpa using ratio_le_sum_cross)
  refine (choice_I2_lower_bound.unit_coer _ (pair_elimination_map_depends_on_single_coord (Function.partialInv e) (Function.invFun e'))).congr fun x => ?_
  rw [choice_alpha_exponential_bound _ fun _ _ _ _ _ _ _ _ _ t o => absurd t.1.2 o.not_gt]
  exact (curry_surjective_composition (fun j => ⟨e j, Function.partialInv_left e.injective j⟩)
    (Function.invFun_surjective e'.injective) x).symm

end
end entropy_decomposition_determinant.decomposition_data_ball_containment_transcendence.permutation_extension
