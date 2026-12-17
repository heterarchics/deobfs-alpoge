module

public import Proofs.pairing_norm_invariance

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations

variable {F F' : Flat} {I I' : Finset Nat_index_type} {r : tagged_rmk (invariant_point_nearby I × invariant_point_nearby I') (invariant_point_nearby I × invariant_point_nearby I')}

abbrev product_correlation (F F' : Flat) (I I' : Finset Nat_index_type) (r : tagged_rmk (invariant_point_nearby I × invariant_point_nearby I') (invariant_point_nearby I × invariant_point_nearby I')) : Prop :=
  asymptotic_convergence_condition F (iterated_ultrafilter_prod : Filter (ℕ × bounded_to_subring)) 1 (fun c z => (flat_case_split_snd F' I c.1 z).mul (flat_case_split_snd F' I' c.2 z))
    (fun k z => (flat_case_split F I k.1 z).mul (flat_case_split F I' k.2 z)) r

theorem product_of_correlations {S C C' : Type} {𝒰 : Filter S} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
    {u : C → ∀ σ, weighted_family (𝒜 σ)} {u' : C' → ∀ σ, weighted_family (ℬ σ)} (h : vanishing_weight_condition 𝒰 u) (h' : vanishing_weight_condition 𝒰 u') :
    vanishing_weight_condition 𝒰 fun (c : C × C') σ => (u c.1 σ).mul (u' c.2 σ) := fun c => by
  simpa only [weighted_family.mul_norm_eq_max, max_self] using (h c.1).max (h' c.2)

theorem exists_product_correlation (hm : flat_equivalence F F') (hF : F.diophantine_approximation_main_4) (hF' : F'.diophantine_approximation_main_4) (I I' : Finset Nat_index_type) :
    ∃ r, product_correlation F F' I I' r ∧ r.good_shift_structure := by
  refine ultrafilter_limit_exists_indexed_norm_entropy_fiber_2 F iterated_ultrafilter_prod one_pos _ _ (product_of_correlations filter_tendsto_flat_case_split_snd filter_tendsto_flat_case_split_snd)
    (product_of_correlations filter_tendsto_left_case filter_tendsto_left_case) fun c k => ?_
  obtain ⟨B, hB⟩ := eventually_bounded_by_constant hm hF hF' c.1 k.1
  obtain ⟨B', hB'⟩ := eventually_bounded_by_constant hm hF hF' c.2 k.2
  refine ⟨B * B', ?_⟩
  filter_upwards [hB, hB'] with z hB hB'
  rw [ex_multiplicative_in_product]
  exact mul_le_mul hB hB' (flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F 1 _) ((flat_instance_indexed_norm_entropy_fiber.ex_nonneg_flat_instance_energy_2 F 1 _).trans hB)

theorem product_correlation.rmk_dual (hm : flat_equivalence F F') (h : product_correlation F F' I I' r) : product_correlation F' F I I' r.rmk_dual := by
  have h' : asymptotic_convergence_condition F' (iterated_ultrafilter_prod : Filter (ℕ × bounded_to_subring)) 1 (fun k z => ((flat_case_split F I k.1 z).mul (flat_case_split F I' k.2 z)).rmk_dual)
      (fun c z => ((flat_case_split_snd F' I c.1 z).mul (flat_case_split_snd F' I' c.2 z)).rmk_dual) r.rmk_dual := asymptotic_convergence_condition.rmk_dual hm @h
  simp only [norm_mul_distrib, fst_comp_eq] at h'
  exact @h'

theorem product_correlation.pair_with_basepoint_left_R (hF : F.diophantine_approximation_main_4) (h : product_correlation F F' I I' r) {x : path_2 Nat_index_type} (hx : is_valid_indexed_element I x)
    (hσ : 0 < indexed_norm I x) (b : ℝ) (k : invariant_point_nearby I') : r.monotone_in_tau (embed_weighted_pair I x b, k) (extend_by_branch I path_2.zero_2, k) := by
  rw [embed_weighted_pair_simplification hx hσ]
  exact asymptotic_convergence_condition.pair_with_basepoint_left_R F one_pos @h filter_tendsto_left_case (Eventually.of_forall fun z => (zero_config_valid z).2) (eventually_ex_nonpos hF _) k

theorem product_correlation.pair_with_basepoint_right_R (hF : F.diophantine_approximation_main_4) (h : product_correlation F F' I I' r) {x : path_2 Nat_index_type} (hx : is_valid_indexed_element I' x)
    (hσ : 0 < indexed_norm I' x) (b : ℝ) (k : invariant_point_nearby I) : r.monotone_in_tau (k, embed_weighted_pair I' x b) (k, extend_by_branch I' path_2.zero_2) := by
  rw [embed_weighted_pair_simplification hx hσ]
  exact asymptotic_convergence_condition.pair_with_basepoint_right_R F one_pos @h filter_tendsto_left_case (Eventually.of_forall fun z => (zero_config_valid z).2) (eventually_ex_nonpos hF _) k

theorem tendsto_ratio_eq {S : Type} {𝒰 : Filter S} [𝒰.NeBot] {P Q : S → ℝ} {p q : ℝ} (hP : Tendsto P 𝒰 (𝓝 p))
    (hQ : Tendsto Q 𝒰 (𝓝 q)) (h : ∀ η > (1 : ℝ), ∀ᶠ σ in 𝒰, P σ ≤ η * Q σ ∧ Q σ ≤ η * P σ) : p = q := by
  have key : ∀ {p q : ℝ}, (∀ η > (1 : ℝ), p ≤ η * q) → p ≤ q := fun {p q} hpq => by
    have hlim : Tendsto (fun η : ℝ => η * q) (𝓝[>] 1) (𝓝 (1 * q)) :=
      (tendsto_id.mul_const q).mono_left nhdsWithin_le_nhds
    rw [one_mul] at hlim
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hpq)
  exact le_antisymm
    (key fun η hη => le_of_tendsto_of_tendsto hP (hQ.const_mul η) ((h η hη).mono fun _ h => h.1))
    (key fun η hη => le_of_tendsto_of_tendsto hQ (hP.const_mul η) ((h η hη).mono fun _ h => h.2))

section cover
variable {ι κ : Type} [Fintype ι] [Fintype κ] {b : κ → Tag (path_2 Nat_index_type × path_2 Nat_index_type)}
  {a : ι → Tag (path_2 Nat_index_type × path_2 Nat_index_type)}

def combined_flat_eval (F : Flat) (I I' : Finset Nat_index_type) (b : κ → Tag (path_2 Nat_index_type × path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type × path_2 Nat_index_type))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => (canonical_energy_state (I ∪ I') j ((b k).c.1.add (b k).c.2)).up (-(b k).h))
    (fun i => (canonical_energy_state (I ∪ I') j ((a i).c.1.add (a i).c.2)).up (a i).h) m).ex F 1

def split_flat_eval (F : Flat) (I I' : Finset Nat_index_type) (b : κ → Tag (path_2 Nat_index_type × path_2 Nat_index_type)) (a : ι → Tag (path_2 Nat_index_type × path_2 Nat_index_type))
    (m : Matrix κ ι ℚ) (j : ℕ) : ℝ :=
  (onepoint_action 1 (fun k => ((canonical_energy_state I j (b k).c.1).mul (canonical_energy_state I' j (b k).c.2)).up (-(b k).h))
    (fun i => ((canonical_energy_state I j (a i).c.1).mul (canonical_energy_state I' j (a i).c.2)).up (a i).h) m).ex F 1

variable (m : Matrix κ ι ℚ) (hb : ∀ k, is_valid_indexed_element I (b k).c.1 ∧ is_valid_indexed_element I' (b k).c.2)
  (ha : ∀ i, is_valid_indexed_element I (a i).c.1 ∧ is_valid_indexed_element I' (a i).c.2)
include hb ha

theorem combined_eval_converges {r₀ : tagged_rmk (path_2 Nat_index_type) (path_2 Nat_index_type)} (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r₀) : Tendsto (combined_flat_eval F I I' b a m) ultrafilter_on_naturals
    (𝓝 (r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m)) := by
  have h := h₀ (I ∪ I') (Tag.map (fun p : path_2 Nat_index_type × path_2 Nat_index_type => p.1.add p.2) ∘ b)
    (Tag.map (fun p : path_2 Nat_index_type × path_2 Nat_index_type => p.1.add p.2) ∘ a) m
    (fun k => (hb k).1.add (hb k).2) fun i => (ha i).1.add (ha i).2
  exact h.congr fun _ => rfl

theorem product_correlation.split_eval_converges (h : product_correlation F F' I I' r) :
    Tendsto (fun z : ℕ × bounded_to_subring => split_flat_eval F I I' b a m z.2.2.2) iterated_ultrafilter_prod
      (𝓝 (r.N (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ b) (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ a) m)) := by
  refine (h _ _ m).congr fun z => matrix_ex_respects_eqv one_pos (fun k => ?_) (fun i => ?_) m
  · simp only [Function.comp, Tag.map, Prod.map, flat_case_split_inl_eq (hb k).1, flat_case_split_inl_eq (hb k).2, one_mul]
    exact equiv_refl_inner_product_convergence _
  · simp only [Function.comp, Tag.map, Prod.map, one_mul]
    exact eqv_up_compat (eqv_mul_compat_equivalence_correlation_flat_eval (flat_case_split_inl_snd_eqv (ha i).1 z) (flat_case_split_inl_snd_eqv (ha i).2 z)) _

theorem combined_split_ratio_bounded (hd : Disjoint I I') {η : ℝ} (hη : 1 < η) : ∀ᶠ j in atTop,
    combined_flat_eval F I I' b a m j ≤ η * split_flat_eval F I I' b a m j ∧ split_flat_eval F I I' b a m j ≤ η * combined_flat_eval F I I' b a m j :=
  opaque_theorem_4 F hd b a m hb ha hη

theorem product_correlation.pair_test_set {r₀ : tagged_rmk (path_2 Nat_index_type) (path_2 Nat_index_type)} (h : product_correlation F F' I I' r) (h₀ : flat_limit_convergence_indexed_norm_entropy_fiber_2 F r₀)
    (hd : Disjoint I I') :
    r.N (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ b) (Tag.map (Prod.map (extend_by_branch I) (extend_by_branch I')) ∘ a) m =
      r₀.N (Tag.map (fun p => p.1.add p.2) ∘ b) (Tag.map (fun p => p.1.add p.2) ∘ a) m := by
  have hP := (combined_eval_converges m hb ha h₀).comp tendsto_snd_snd_snd_prod
  have hQ := product_correlation.split_eval_converges m hb ha @h
  refine NNReal.coe_injective (tendsto_ratio_eq hP hQ fun η hη => ?_).symm
  filter_upwards [tendsto_snd_snd_snd_atTop_prod.eventually (combined_split_ratio_bounded (F := F) m hb ha hd hη)] with z hz
  rwa [Function.comp_apply]

end cover

theorem eventually_nonempty_equivalence_correlation_flat_eval (I I' : Finset Nat_index_type) :
    ∀ᶠ z in (iterated_ultrafilter_prod : Filter (ℕ × bounded_to_subring)), Nonempty (hypothesis_bundle_cocycle_weight_difference I z.2.2.2) ∧ Nonempty (hypothesis_bundle_cocycle_weight_difference I' z.2.2.2) :=
  ((card_finset_le_snd_snd_snd_prod I).mono fun _ => hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists).and ((card_finset_le_snd_snd_snd_prod I').mono fun _ => hypothesis_bundle_cocycle_weight_difference.tower_morphism_exists)

theorem ramification_data_hahn_series_order_ramification.nonempty_partition_exists {r₀ : tagged_rmk (path_2 Nat_index_type) (path_2 Nat_index_type)} (S : ramification_data_hahn_series_order_ramification F F' r₀) (hd : Disjoint I I') :
    Nonempty (product_extension_data r₀ I I') := by
  obtain ⟨valuation_module, hA, hsA⟩ := exists_flat_comparison S.mirror S.double_variable_polynomial_map S.diophantine_main I
  obtain ⟨growth_factor_expr, hB, hsB⟩ := exists_flat_comparison S.mirror S.double_variable_polynomial_map S.diophantine_main I'
  obtain ⟨r, h, hs⟩ := exists_product_correlation S.mirror S.double_variable_polynomial_map S.diophantine_main I I'
  have h' : product_correlation F' F I I' r.rmk_dual := product_correlation.rmk_dual S.mirror @h
  exact ⟨{
    A := S.ring_hom_lifting @hA hsA
    B := S.ring_hom_lifting @hB hsB
    r := r
    commutation_preserves_relation := hs
    mul := asymptotic_convergence_condition.mul F one_pos @hA @hB @h filter_tendsto_flat_case_split_snd filter_tendsto_left_case filter_tendsto_flat_case_split_snd filter_tendsto_left_case
      (eventually_nonempty_equivalence_correlation_flat_eval I I')
    agree := fun _ _ m hb ha => product_correlation.pair_test_set m hb ha @h S.flat_limit_conv hd
    pair_with_basepoint_left := fun _ b u hx hσ => norm_structure_indexed_norm_entropy_fiber.monotone_in_tau.limit_implies_weak_limit (product_correlation.pair_with_basepoint_left_R S.diophantine_main @h' hx hσ (-b) u)
    pair_with_basepoint_right := fun _ b u hx hσ => norm_structure_indexed_norm_entropy_fiber.monotone_in_tau.limit_implies_weak_limit (product_correlation.pair_with_basepoint_right_R S.diophantine_main @h' hx hσ (-b) u)
    pair_with_basepoint_left_R := fun _ b τ hx hσ => product_correlation.pair_with_basepoint_left_R S.double_variable_polynomial_map @h hx hσ b τ
    pair_with_basepoint_right_R := fun _ b τ hx hσ => product_correlation.pair_with_basepoint_right_R S.double_variable_polynomial_map @h hx hσ b τ }⟩

end entropy_decomposition_determinant.indexed_norm_entropy_fiber.approximation_mod_relations
