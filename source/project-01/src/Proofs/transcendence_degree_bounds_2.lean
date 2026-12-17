import Mathlib
import Proofs.transcendence_approximation
import Proofs.derivation_independence_bound
import Proofs.alg_indep_transcendence
import Proofs.transcendence_degree_bound_3
import Proofs.sl2_matrix_divisibility
import Proofs.transcendence_degree_2
import Proofs.germ_transcendence_degree
import Proofs.intermediate_field_degree
import Proofs.hecke_relation_transcendence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace transcendence_approximation_main.C

open abc_analytic_foundation ideal_geometry_conjectures bounded_height_finiteness MvPolynomial
open roth_type_height_bounds (specialized_dimension)

noncomputable section

def transcendence_degree_bound_property : Prop :=
  ∀ (K : IntermediateField ℚ ℂ), Countable K → ∀ (ι : Type) (δ : ℕ) (ξ : ι → ℂ), 1 ≤ δ →
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ clifford_algebra_relations K δ ξ S) → ∀ i a : ι,
      Transcendental K (ξ i) → ∀ N : ℕ, j_related_by_hecke N (ξ i) (ξ a) → N ≤ δ

def elliptic_derivation_approximation_property : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ)
    (J T1 I : Finset (Fin n)), K ≤ k → transcendence_setup_transcendence_approximation_main k x J T1 I → 2 ≤ δ →
    ∃ (intermediate_field_witness : ℕ) (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin n → ℂ)
      (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n)) (ξ : Fin n → ℂ),
      intermediate_field_witness ≤ δ ^ ex n ∧ (∀ z, z ∈ C ↔ D z = 0) ∧ IsAlgClosed C ∧ (∀ c : K, (c : ℂ) ∈ C) ∧
      transcendence_approximation_condition K intermediate_field_witness δ ξ x ∧ ξ = append_five Q R ∧ (∀ i, i ∉ J → D (t i) ≠ 0) ∧ (∀ i, Q i ^ 3 ≠ R i ^ 2) ∧
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) ∧
      (∀ i, i ∈ J → ξ i ∈ C) ∧
      ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)}

theorem combined_field_property (rat : homomorphism_height_bound) (log : godel_class_exists) (phi : pairwise_relation_polynomial) : transcendence_degree_bound_property :=
  fun K hK _ _ _ h1 c i a tr N h => @transcendence_approximation_main.R.relation_degree_bound_general rat log phi K hK _ _ _ h1 c i a tr N h

theorem approximation_degree_monotone_transcendence_degree_bounds_3 {K : IntermediateField ℚ ℂ} {n : ℕ} {d d' e : ℕ} {ξ x : Fin n → ℂ} (h : transcendence_approximation_condition K d e ξ x)
    (hd : d ≤ d') : transcendence_approximation_condition K d' e ξ x := by
  refine ⟨h.1, h.2.1, fun S => (h.2.2 S).imp id fun ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2.trans hd, h3, h4⟩⟩

theorem non_algebraic_implies_transcendental_approximation {n : ℕ} {K k : IntermediateField ℚ ℂ} (h_field_le : K ≤ k) {x ξ : Fin n → ℂ} {d e : ℕ}
    (h : transcendence_approximation_condition K d e ξ x) {i : Fin n} (hi : ¬ IsAlgebraic k (x i)) : Transcendental K (ξ i) := by
  rintro ⟨p, hp0, hp⟩
  apply hi
  have h1 : aeval ξ (Polynomial.aeval (X i : MvPolynomial (Fin n) K) p) = 0 := by
    rw [← Polynomial.aeval_algHom_apply, aeval_X]
    exact hp
  have h2 := h.1 _ h1
  rw [← Polynomial.aeval_algHom_apply, aeval_X] at h2
  let φ : K →+* k := IntermediateField.inclusion h_field_le
  exact is_algebraic_extension_of_subfield φ (fun _ => rfl) ⟨p, hp0, h2⟩

theorem low_transcendence_degree_implies_algebraic_relation {C : IntermediateField ℚ ℂ} {u v : ℂ} (h : rank_in_subset C {u, v} ≤ 1) :
    ∃ H : MvPolynomial (Fin 2) C, H ≠ 0 ∧ aeval ![u, v] H = 0 := by
  by_cases huv : u = v
  · refine ⟨X 0 - X 1, ?_, by simp [huv]⟩
    intro h0
    have h2 := congrArg (MvPolynomial.eval (fun j : Fin 2 => if j = 0 then (1 : C) else 0)) h0
    simp at h2
  · by_contra hno
    push Not at hno
    have hind : AlgebraicIndependent C ![u, v] := by
      rw [algebraicIndependent_iff]
      intro H hH
      by_contra h0
      exact hno H h0 hH
    have h1 : (AlgebraicIndependent.matroid C ℂ).Indep {u, v} := by
      rw [AlgebraicIndependent.matroid_indep_iff]
      have := hind.to_subtype_range
      have e : Set.range ![u, v] = {u, v} := by
        ext z
        simp [Matrix.range_cons, Set.mem_insert_iff, eq_comm]
        exact or_comm
      rw [e] at this
      exact this
    have h2 := h1.eRk_eq_encard
    rw [Set.encard_pair huv] at h2
    have h3 : rank_in_subset C {u, v} = 2 := h2
    rw [h3] at h
    exact absurd h (by decide)

theorem transcendence_degree_ring_hom_monotone {L1 L2 : Type} [Field L1] [Field L2] [Algebra L1 ℂ] [Algebra L2 ℂ] (φ : L1 →+* L2)
    (hφ : ∀ c, algebraMap L2 ℂ (φ c) = algebraMap L1 ℂ c) (A : Set ℂ) : rank_in_subset L2 A ≤ rank_in_subset L1 A := by
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid L2 ℂ).exists_isBasis' A
  show (AlgebraicIndependent.matroid L2 ℂ).eRk A ≤ (AlgebraicIndependent.matroid L1 ℂ).eRk A
  rw [← hB.encard_eq_eRk]
  have h1 := hB.indep
  rw [AlgebraicIndependent.matroid_indep_iff] at h1
  have hind : (AlgebraicIndependent.matroid L1 ℂ).Indep B := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    unfold AlgebraicIndepOn at h1 ⊢
    rw [algebraicIndependent_iff] at h1 ⊢
    intro p hp
    have e : (algebraMap L2 ℂ).comp φ = algebraMap L1 ℂ := RingHom.ext hφ
    have h2 := h1 (MvPolynomial.map φ p) (by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, e, ← MvPolynomial.aeval_def]
      exact hp)
    exact MvPolynomial.map_injective φ φ.injective (by rw [h2, map_zero])
  exact hind.encard_le_eRk_of_subset hB.subset

theorem transcendence_degree_inequality_proved {n : ℕ} {K C : IntermediateField ℚ ℂ} (hKC : ∀ c : K, (c : ℂ) ∈ C) {J T1 I S : Finset (Fin n)}
    (h_subset_2 : I ⊆ T1) (h_intro_25 : Disjoint S J) {t ξ : Fin n → ℂ} {w : Option (Fin n) → ℂ} {a : Fin n → Option (Fin n)}
    (hJC : ∀ i, i ∈ J → ξ i ∈ C)
    (hypotheses_imply_all_satisfying : ∀ i, i ∉ J → (∀ b, a i = some b → b ∈ T1 \ I) ∧ t i ∈ IntermediateField.adjoin C {w (a i)})
    (h : (S.card : ℕ∞) + 1 ≤ rank_in_subset C (Set.range fun i : S => t i) + rank_in_subset C (Set.range fun i : S => ξ i)) :
    S.card + specialized_dimension K (fun i : J => ξ i) + I.card ≤ T1.card + specialized_dimension K ξ := by
  classical
  let unit_congruence_pair : Finset (Option (Fin n)) := insert none ((T1 \ I).image some)
  have flat_subproperty_from_valuation_separation : rank_in_subset C (Set.range fun i : S => t i) ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
    have hsub : ∀ z ∈ Set.range (fun i : S => t i),
        IsAlgebraic (IntermediateField.adjoin C (w '' (unit_congruence_pair : Set (Option (Fin n))))) z := by
      rintro _ ⟨i, rfl⟩
      have hi : (i : Fin n) ∉ J := fun h => Finset.disjoint_left.mp h_intro_25 i.2 h
      obtain ⟨ha, hti⟩ := hypotheses_imply_all_satisfying i hi
      have hw : w (a i) ∈ w '' (unit_congruence_pair : Set (Option (Fin n))) := by
        refine ⟨a i, ?_, rfl⟩
        cases hai : a i with
        | none => simp [unit_congruence_pair]
        | some b => simpa [unit_congruence_pair] using ha b hai
      have hmem : t i ∈ IntermediateField.adjoin C (w '' (unit_congruence_pair : Set (Option (Fin n)))) :=
        IntermediateField.adjoin.mono C _ _ (Set.singleton_subset_iff.mpr hw) hti
      exact isAlgebraic_algebraMap (R := IntermediateField.adjoin C (w '' (unit_congruence_pair : Set (Option (Fin n)))))
        (A := ℂ) ⟨t i, hmem⟩
    have h1 := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_2_transcendence_degree_algebraic_union C ℂ _ _ hsub
    calc rank_in_subset C (Set.range fun i : S => t i)
        ≤ rank_in_subset C ((Set.range fun i : S => t i) ∪ w '' (unit_congruence_pair : Set (Option (Fin n)))) :=
          (AlgebraicIndependent.matroid C ℂ).eRk_mono Set.subset_union_left
      _ = rank_in_subset C (w '' (unit_congruence_pair : Set (Option (Fin n)))) := h1
      _ ≤ (w '' (unit_congruence_pair : Set (Option (Fin n)))).encard := (AlgebraicIndependent.matroid C ℂ).eRk_le_encard _
      _ ≤ (unit_congruence_pair : Set (Option (Fin n))).encard := Set.encard_image_le _ _
      _ = (unit_congruence_pair.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) := by
        have h2 : unit_congruence_pair.card ≤ (T1 \ I).card + 1 := by
          refine (Finset.card_insert_le _ _).trans ?_
          rw [Finset.card_image_of_injective _ (Option.some_injective _)]
        exact_mod_cast h2
  set A : Set ℂ := Set.range ξ with ha_def_2
  set B : Set ℂ := Set.range fun i : J => ξ i with b_def
  have hBA : A ∪ B = A := Set.union_eq_left.mpr (by rintro _ ⟨j, rfl⟩; exact ⟨j, rfl⟩)
  have hc := ideal_geometry_conjectures.S.algebraic_independence_transcendence_degree.alg_indep_result_3_transcendence_degree_addition_formula K ℂ A B
  rw [hBA] at hc
  have hsub : ∀ z ∈ IntermediateField.adjoin K B, z ∈ C := by
    intro z hz
    have h1 : (IntermediateField.adjoin K B).toSubfield ≤ C.toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩)
      · exact hKC c
      · exact hJC j j.2
    exact h1 hz
  let φ : IntermediateField.adjoin K B →+* C :=
    { toFun := fun c => ⟨c, hsub c c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have h2 : rank_in_subset C A ≤ rank_in_subset (IntermediateField.adjoin K B) A := transcendence_degree_ring_hom_monotone φ (fun _ => rfl) A
  have h3 : rank_in_subset C (Set.range fun i : S => ξ i) ≤ rank_in_subset C A :=
    (AlgebraicIndependent.matroid C ℂ).eRk_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i, rfl⟩)
  have hξ : ((specialized_dimension K ξ : ℕ) : ℕ∞) = rank_in_subset K A := roth_type_height_bounds.matrix_bound_from_data.transcendence_degree_eq_range ξ
  have h_dim_eq_rank : ((specialized_dimension K (fun i : J => ξ i) : ℕ) : ℕ∞) = rank_in_subset K B := roth_type_height_bounds.matrix_bound_from_data.transcendence_degree_eq_range _
  have key : ((S.card + 1 + specialized_dimension K (fun i : J => ξ i) : ℕ) : ℕ∞) ≤
      (((T1 \ I).card + 1 + specialized_dimension K ξ : ℕ) : ℕ∞) := by
    have e1 : ((S.card + 1 + specialized_dimension K (fun i : J => ξ i) : ℕ) : ℕ∞) = (S.card : ℕ∞) + 1 + rank_in_subset K B := by
      push_cast
      rw [h_dim_eq_rank]
    have e2 : (((T1 \ I).card + 1 + specialized_dimension K ξ : ℕ) : ℕ∞) = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rank_in_subset K A := by
      push_cast
      rw [hξ]
    rw [e1, e2]
    calc (S.card : ℕ∞) + 1 + rank_in_subset K B
        ≤ rank_in_subset C (Set.range fun i : S => t i) + rank_in_subset C (Set.range fun i : S => ξ i) + rank_in_subset K B := add_le_add h le_rfl
      _ ≤ (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rank_in_subset (IntermediateField.adjoin K B) A + rank_in_subset K B :=
          add_le_add (add_le_add flat_subproperty_from_valuation_separation (h3.trans h2)) le_rfl
      _ = (((T1 \ I).card + 1 : ℕ) : ℕ∞) + rank_in_subset K A := by
          rw [hc]
          ring
  have F_a_relation : S.card + 1 + specialized_dimension K (fun i : J => ξ i) ≤ (T1 \ I).card + 1 + specialized_dimension K ξ := by exact_mod_cast key
  have theorem_aux : (T1 \ I).card = T1.card - I.card := Finset.card_sdiff_of_subset h_subset_2
  have hle : I.card ≤ T1.card := Finset.card_le_card h_subset_2
  omega

theorem main_result_from_hypotheses_transcendence_degree_bounds_3 (hL : transcendence_degree_bound_property) (hW : elliptic_derivation_approximation_property) (log_height_rational_bound : homomorphism_height_bound) : separation_implies_finiteness := by
  intro n δ K k x J T1 I h_field_le pos hδ
  classical
  have hKc : Countable K := by
    have := pos.homogeneous_independent_count_bound
    exact Function.Injective.countable (f := fun c : K => (⟨c, h_field_le c.2⟩ : k))
      (fun a b h => Subtype.ext (congrArg (fun z : k => (z : ℂ)) h))
  obtain ⟨intermediate_field_witness, C, D, t, P, Q, R, w, a, ξ, h_bound_82, hCD, h_pq_factorization, hKC, h_kc, hξ, h_diff_det, hQR, h_extra_48, hJC, hypotheses_imply_all_satisfying⟩ :=
    hW n δ K k x J T1 I h_field_le pos hδ
  have h_transcendence_cond : transcendence_approximation_condition K (δ ^ ex n) δ ξ x := approximation_degree_monotone_transcendence_degree_bounds_3 h_kc h_bound_82
  refine ⟨ξ, h_transcendence_cond, ?_, ?_⟩
  · intro i a' N hi h
    have hi' : ¬ IsAlgebraic k (x i) := fun h' => hi ((pos.mem i).mpr h')
    exact hL K hKc (Fin n) (δ ^ ex n) ξ (Nat.one_le_pow _ _ (by omega)) h_transcendence_cond.2.2 i a'
      (non_algebraic_implies_transcendental_approximation h_field_le h_transcendence_cond hi') N h
  · intro S h_intro_25 h_product_bound_5
    by_cases hS : S = ∅
    · subst hS
      have h1 : specialized_dimension K (fun i : J => ξ i) ≤ specialized_dimension K ξ :=
        weierstrass_height_lattice.germ_transcendence_degree.adjoin_transcendence_degree_monotone _ _ fun j => isAlgebraic_algebraMap (R := IntermediateField.adjoin K (Set.range ξ))
          (A := ℂ) ⟨ξ j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
      have h2 : I.card ≤ T1.card := Finset.card_le_card pos.sub
      simp only [Finset.card_empty]
      omega
    · have kernel_nonzero : Nonempty S := by
        obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hS
        exact ⟨⟨i, hi⟩⟩
      have disjoint_not_mem : ∀ i ∈ S, i ∉ J := fun i hi h_not_mem => Finset.disjoint_left.mp h_intro_25 hi h_not_mem
      have hconst : ∀ f : ℂ, D f = 0 → ∃ c : C, algebraMap C ℂ c = f := fun f hf =>
        ⟨⟨f, (hCD f).mpr hf⟩, rfl⟩
      have hA := ideal_geometry_conjectures.transcendental_integrability.derivation_algebraic_independence_bound_holds C ℂ D hconst S (fun i : S => t i) (fun i => P i) (fun i => Q i) (fun i => R i)
        (fun i => h_diff_det i (disjoint_not_mem i i.2)) (fun i => hQR i) (fun i => h_extra_48 i)
      rcases hA with hrk | ⟨i, k', hik, height_of_pair_u_one, hx2⟩
      · apply transcendence_degree_inequality_proved hKC pos.sub h_intro_25 hJC hypotheses_imply_all_satisfying
        have e : (append_five (fun i : S => Q i) (fun i : S => R i)) = fun i : S => ξ i := by
          funext i
          rw [hξ]
          rfl
        rw [e] at hrk
        simpa using hrk
      · exfalso
        obtain ⟨H, h_alg_indep_apply, hH⟩ := low_transcendence_degree_implies_algebraic_relation height_of_pair_u_one
        obtain ⟨G, h_min_spec, hG⟩ := low_transcendence_degree_implies_algebraic_relation hx2
        have hR := log_height_rational_bound C D ![t i, t k'] ![P i, P k'] ![Q i, Q k'] ![R i, R k'] H G
          (fun j => by
            fin_cases j
            · exact ⟨h_diff_det i (disjoint_not_mem i i.2), hQR i, (h_extra_48 i).1, (h_extra_48 i).2.1, (h_extra_48 i).2.2⟩
            · exact ⟨h_diff_det k' (disjoint_not_mem k' k'.2), hQR k', (h_extra_48 k').1, (h_extra_48 k').2.1, (h_extra_48 k').2.2⟩)
          h_alg_indep_apply h_min_spec (by simpa using hH) (by
            have e : append_five ![Q i, Q k'] ![R i, R k'] = ![append_five Q R i, append_five Q R k'] := by
              funext j
              fin_cases j <;> rfl
            rw [e]
            exact hG)
        obtain ⟨N, -, hN⟩ := hR
        have e0 : append_five ![Q i, Q k'] ![R i, R k'] 0 = ξ i := by rw [hξ]; rfl
        have e1 : append_five ![Q i, Q k'] ![R i, R k'] 1 = ξ k' := by rw [hξ]; rfl
        rw [e0, e1] at hN
        exact h_product_bound_5 i i.2 k' k'.2 (fun h => hik (Subtype.ext h)) N hN

theorem main_result_extended (hW : derivation_approximation_existence_transcendence_approximation_main → godel_class_exists → elliptic_derivation_approximation_property) : derivation_approximation_existence_transcendence_approximation_main → homomorphism_height_bound → godel_class_exists → pairwise_relation_polynomial → separation_implies_finiteness :=
  fun d r l p => main_result_from_hypotheses_transcendence_degree_bounds_3 (combined_field_property r l p) (hW d l) r

end

end transcendence_approximation_main.C
