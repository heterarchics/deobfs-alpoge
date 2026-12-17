import Proofs.graded_support_derivations
import Proofs.witt_vector_evaluation_2

open MvPolynomial Finsupp
noncomputable section
namespace bounded_height_framework.weighted_degree_support
open entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions

private theorem kill_compl_coeff_map_weighted_degree_support_2 {R σ τ : Type} [CommRing R] {f : σ → τ} (hf : Function.Injective f)
    (β : σ →₀ ℕ) (G : MvPolynomial τ R) : (killCompl hf G).coeff β = G.coeff (β.mapDomain f) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial s c =>
    by_cases hs : ↑s.support ⊆ Set.range f
    · rw [← mapDomain_comapDomain f hf s hs, killCompl_monomial_mapDomain, coeff_monomial, coeff_monomial]
      simp only [(mapDomain_injective hf).eq_iff]
    · have kernel_nonzero : s ≠ β.mapDomain f := by
        rintro rfl
        refine hs fun x hx => ?_
        obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 (mapDomain_support hx)
        exact ⟨y, rfl⟩
      rw [killCompl_monomial_eq_zero_of_not_subset hf c hs, coeff_monomial]
      simp [kernel_nonzero]
  | add G H hG hH => simp [hG, hH]

private theorem weight_map_domain_eq {σ τ : Type} (g : σ → τ) (w : τ → ℕ) (β : σ →₀ ℕ) :
    weight w (β.mapDomain g) = weight (w ∘ g) β := by
  rw [weight_apply, weight_apply, sum_mapDomain_index (by simp) (by simp [add_mul])]
  rfl

private theorem weight_eq_sum_coefficient_decomposition (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (a : spanning_communicator_condition dep) :
    weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a = ∑ l, iterated_power_tower_bounded_height_finiteness p a l := by
  simp only [iterated_power_tower_bounded_height_finiteness, weight_apply, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp

private theorem weight_additive_on_coefficient_decomposition (p : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {a b c : spanning_communicator_condition dep}
    (h : iterated_power_tower_bounded_height_finiteness p b = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p c) :
    weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) b =
      weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) a + weight (fun v : tree_node_tree_pullback_submodule dep => p ^ v.1.2) c := by
  rw [weight_eq_sum_coefficient_decomposition, weight_eq_sum_coefficient_decomposition, weight_eq_sum_coefficient_decomposition, h, ← Finset.sum_add_distrib]
  rfl

private theorem coefficient_bound_by_weight (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {a : spanning_communicator_condition dep} {u : tree_node_tree_pullback_submodule dep}
    (hu : a u ≠ 0) : p ^ u.1.2 ≤ iterated_power_tower_bounded_height_finiteness p a u.1.1 := by
  have h := le_weight_of_ne_zero' (fun v : tree_node_tree_pullback_submodule dep => if v.1.1 = u.1.1 then p ^ v.1.2 else 0) hu
  simpa [iterated_power_tower_bounded_height_finiteness] using h

private theorem finsupp_map_single (p : ℕ) {ι : Type} [DecidableEq ι] {dep : ι → ℕ} (v : tree_node_tree_pullback_submodule dep) (l : ι) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v 1) l = if v.1.1 = l then p ^ v.1.2 else 0 := by
  simp [iterated_power_tower_bounded_height_finiteness, weight_single]

private theorem coefficient_decomposition_support_identity {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {K : Type} [Field K]
    {I a : spanning_communicator_condition dep} {v : tree_node_tree_pullback_submodule dep} (ha : a ∈ (D p K I (X v)).support) :
    iterated_power_tower_bounded_height_finiteness p (Finsupp.single v 1) = iterated_power_tower_bounded_height_finiteness p a + iterated_power_tower_bounded_height_finiteness p I := by
  obtain ⟨b, hb, e⟩ := derivation_support_bound ha
  rw [support_X, Finset.mem_singleton] at hb
  rwa [hb] at e

private def kill_complement_composed_map (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} {dep : ι → ℕ} (S : Set (tree_node_tree_pullback_submodule dep)) :
    main_hypotheses_bundle_automorphic_transfer_framework_2 K dep →ₐ[K] MvPolynomial {v // v ∉ S} (main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) :=
  ((killCompl (R := main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) Subtype.val_injective).restrictScalars K).comp (distance_bound_for_approximants_probabilistic_independence_bounds p dep K)

private theorem kill_complement_coefficient_formula {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
    (S : Set (tree_node_tree_pullback_submodule dep)) (Q : main_hypotheses_bundle_automorphic_transfer_framework_2 K dep) (β : {v // v ∉ S} →₀ ℕ) :
    (kill_complement_composed_map p K S Q).coeff β = D p K (β.mapDomain Subtype.val) Q :=
  kill_compl_coeff_map_weighted_degree_support_2 _ _ _

theorem algebraic_embedding_coefficient_match_weighted_degree_support_3 : algebraic_embedding_coefficient_match_weighted_degree_support_2 := by
  intro p _ K _ r n S hS
  classical
  refine ⟨kill_complement_composed_map p K S, ⟨fun v boolean_component_weight => ?_, fun v β hβ => ?_, fun Q y hQ β a ha => ?_⟩, kill_complement_coefficient_formula S⟩
  · have h_mem_set_3 : v ∈ S := by
      by_contra h
      exact boolean_component_weight ⟨⟨v, h⟩, rfl⟩
    ext β : 1
    rw [kill_complement_coefficient_formula, coeff_C]
    split_ifs with h0
    · subst h0
      rw [mapDomain_zero, D_zero]
      rfl
    · by_contra kernel_nonzero
      obtain ⟨a, ha⟩ := ne_zero_iff.1 kernel_nonzero
      obtain ⟨u, hu⟩ : ∃ u, β u ≠ 0 := by
        by_contra h
        push Not at h
        exact h0 (Finsupp.ext fun u => (h u).symm)
      have e := congrFun (coefficient_decomposition_support_identity (MvPolynomial.mem_support_iff.2 ha)) u.1.1.1
      have h1 := coefficient_bound_by_weight p (a := β.mapDomain Subtype.val) (u := u.1)
        (by rwa [mapDomain_apply_of_injective Subtype.val_injective])
      rw [finsupp_map_single, Pi.add_apply] at e
      have hp := (Fact.out : p.Prime).one_lt
      split_ifs at e with ht
      · have hlt : v.1.2 < u.1.1.2 := by
          by_contra hle
          exact u.2 (hS v h_mem_set_3 u.1 ht.symm (not_lt.1 hle))
        have := Nat.pow_lt_pow_right hp hlt
        omega
      · have : 0 < p ^ u.1.1.2 := Nat.pow_pos (by omega)
        omega
  · simp only [Function.Embedding.coe_subtype] at hβ ⊢
    rw [MvPolynomial.mem_support_iff, coeff_sub, kill_complement_coefficient_formula] at hβ
    rw [← weight_map_domain_eq]
    by_cases hb : β = Finsupp.single v 1
    · subst hb
      rw [mapDomain_single, (derivation_single_on_X (p := p) (K := K) v.1 v.1).1 rfl, coeff_X] at hβ
      simp at hβ
    · have hX : (X v : MvPolynomial {v // v ∉ S} (main_hypotheses_bundle_automorphic_transfer_framework_2 K (const_fin_fun r n))).coeff β = 0 := by
        rw [coeff_X]
        simp [Ne.symm hb]
      rw [hX, sub_zero] at hβ
      have hI : β.mapDomain Subtype.val ≠ Finsupp.single v.1 1 := by
        rw [← mapDomain_single]
        exact fun h => hb (mapDomain_injective Subtype.val_injective h)
      obtain ⟨a, ha⟩ := ne_zero_iff.1 hβ
      have e := weight_additive_on_coefficient_decomposition p (coefficient_decomposition_support_identity (MvPolynomial.mem_support_iff.2 ha))
      rw [weight_single, smul_eq_mul, one_mul] at e
      have ha0 : a ≠ 0 := by
        rintro rfl
        rw [← constantCoeff_eq, constantCoeff_D_eq_coeff, coeff_X] at ha
        simp [Ne.symm hI] at ha
      obtain ⟨u, hu⟩ := Finsupp.support_nonempty_iff.2 ha0
      have h1 := le_weight_of_ne_zero' (fun v : tree_node_tree_pullback_submodule (const_fin_fun r n) => p ^ v.1.2) (Finsupp.mem_support_iff.1 hu)
      have : 0 < p ^ u.1.2 := Nat.pow_pos (Fact.out : p.Prime).pos
      beta_reduce at h1 e ⊢
      omega
  · simp only [Function.Embedding.coe_subtype]
    rw [kill_complement_coefficient_formula] at ha
    obtain ⟨b, hb, e⟩ := derivation_support_bound ha
    rw [← weight_map_domain_eq, ← weight_additive_on_coefficient_decomposition p e]
    exact hQ b hb

end bounded_height_framework.weighted_degree_support
