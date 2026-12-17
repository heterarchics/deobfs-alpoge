import Proofs.submodule_rank_pair_property
import Proofs.laurent_series_valuation_3

namespace bounded_height_framework.reduced_basis_valuation.Pair.submodule_rank_nullity_projections

open Module

section Rank
variable {k V V' : Type} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

theorem rank_nullity_submodule_submodule_valuation_rank (f : V →ₗ[k] V') (S : Submodule k V) [FiniteDimensional k S] :
    finrank k (S.map f) + finrank k (LinearMap.ker f ⊓ S : Submodule k V) = finrank k S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict] at h1
  have h2 : (LinearMap.ker (f.domRestrict S)).map S.subtype = LinearMap.ker f ⊓ S := by
    rw [LinearMap.domRestrict, LinearMap.ker_comp, Submodule.map_comap_subtype, inf_comm]
  rw [← h2, Submodule.finrank_map_subtype_eq]
  exact h1

theorem rank_inequality_submodule (f : V →ₗ[k] V') {T W : Submodule k V} [FiniteDimensional k W]
    (h : T ≤ W) :
    finrank k (W.map f) + finrank k T ≤ finrank k W + finrank k (T.map f) := by
  have : FiniteDimensional k T := Submodule.finiteDimensional_of_le h
  have hW := rank_nullity_submodule_submodule_valuation_rank f W
  have hT := rank_nullity_submodule_submodule_valuation_rank f T
  have : FiniteDimensional k (LinearMap.ker f ⊓ W : Submodule k V) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hm := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker f) h)
  omega

end Rank

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem fst_map_pow_eq_pow_map_fst (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.fst k F F') = V.map (LinearMap.fst k F F') ^ n :=
  Submodule.map_pow V (AlgHom.fst k F F') n

theorem snd_map_pow_eq_pow_map_snd (V : Submodule k (F × F')) (n : ℕ) :
    (V ^ n).map (LinearMap.snd k F F') = V.map (LinearMap.snd k F F') ^ n :=
  Submodule.map_pow V (AlgHom.snd k F F') n

theorem product_map_fst_distributes (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.fst k F F') =
      V.map (LinearMap.fst k F F') * W.map (LinearMap.fst k F F') :=
  Submodule.map_mul V W (AlgHom.fst k F F')

theorem product_map_snd_distributes (V W : Submodule k (F × F')) :
    (V * W).map (LinearMap.snd k F F') =
      V.map (LinearMap.snd k F F') * W.map (LinearMap.snd k F F') :=
  Submodule.map_mul V W (AlgHom.snd k F F')

theorem frame_pair_condition_downward_closed {X : Frame k F} {X' : Frame k F'} {g : ℕ} {U V : Submodule k (F × F')}
    (left_kernel_of_one_minus_eps : frame_pair_structure X X' g U) (h : V ≤ U) : frame_pair_structure X X' g V :=
  ⟨left_kernel_of_one_minus_eps.genus_2, left_kernel_of_one_minus_eps.union_translated_tiles, h.trans left_kernel_of_one_minus_eps.le, fun u hu => left_kernel_of_one_minus_eps.inj u (h hu)⟩

theorem frame_pair_implies_finite_dimensional [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) {X : Frame k F} {X' : Frame k F'} {g : ℕ}
    {U : Submodule k (F × F')} (left_kernel_of_one_minus_eps : frame_pair_structure X X' g U) : FiniteDimensional k U := by
  have : FiniteDimensional k (X.R 2 0) := hL.h_finite_dim_7 k F _
  let f : U →ₗ[k] X.R 2 0 := ((LinearMap.fst k F F').domRestrict U).codRestrict (X.R 2 0)
    fun u => (left_kernel_of_one_minus_eps.le u.2).1
  refine Module.Finite.of_injective f ?_
  intro u v huv
  have h1 : (u : F × F').1 = (v : F × F').1 := congrArg Subtype.val huv
  have h2 := left_kernel_of_one_minus_eps.inj ((u : F × F') - v) (U.sub_mem u.2 v.2) (Or.inl (by simp [h1]))
  exact Subtype.ext (sub_eq_zero.mp h2)

theorem derivation_transfer (hS : matrix_reduction_step) [alg_closed_char_zero_with_transcendental_ext k F] [alg_closed_char_zero_with_transcendental_ext k F'] {X : Frame k F} {X' : Frame k F'} {g : ℕ} :
    ∀ (a : ℕ) (U : Submodule k (F × F')) (E : divisor_data k F) (E' : divisor_data k F'), frame_pair_structure X X' g U →
      finrank k U = 2 * g + 1 + a → U.map (LinearMap.fst k F F') ≤ bounded_element_submodule k E →
      independent_pair_structure (U.map (LinearMap.snd k F F')) E' →
      ∃ V ≤ U, ∃ E₁ : divisor_data k F, finrank k V = 2 * g + 1 ∧ E₁.degree_2 + a = E.degree_2 ∧
        V.map (LinearMap.fst k F F') ≤ bounded_element_submodule k E₁ ∧ independent_pair_structure (V.map (LinearMap.snd k F F')) E' := by
  intro a
  induction a with
  | zero => exact fun U E E' _ hU hE h_k_exists => ⟨U, le_rfl, E, by simpa using hU, by simp, hE, h_k_exists⟩
  | succ a ih =>
    intro U E E' left_kernel_of_one_minus_eps hU hE h_k_exists
    obtain ⟨U₁, hU₁, E₁, hd, total_coeff_degree, h_approx_condition, h_extra_34⟩ := hS k F F' X X' g U left_kernel_of_one_minus_eps (by omega) E E' hE h_k_exists
    obtain ⟨V, hV, E₂, h1, h2, h3, h4⟩ := ih U₁ E₁ E' (frame_pair_condition_downward_closed left_kernel_of_one_minus_eps hU₁) (by omega) h_approx_condition h_extra_34
    exact ⟨V, hV.trans hU₁, E₂, h1, by push_cast; omega, h3, h4⟩

theorem ideal_product_le_sum [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (A B : divisor_data k F) :
    bounded_element_submodule k A * bounded_element_submodule k B ≤ bounded_element_submodule k (A + B) := by
  rw [Submodule.mul_le]
  intro f hf h hh
  rw [hL.valuation_ring_membership k F] at hf hh ⊢
  intro P
  exact P.val_mono_valuation_algebraic_properties_3 (by rw [Finsupp.add_apply]; omega) (P.field_valuation_mul hL.valuation_log_index_multiplicative_height_valuation_decompositio (hf P) (hh P))

theorem ideal_power_le_smul [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (A : divisor_data k F) (n : ℕ) :
    bounded_element_submodule k A ^ n ≤ bounded_element_submodule k ((n : ℤ) • A) := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simpa using algebraMap_zero_in_valuation (F := F) hL.valuation_ring_membership hL.trivial_on_base (1 : k)
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ((ideal_product_le_sum hL _ _).trans (le_of_eq ?_))
    congr 1
    push_cast
    rw [add_smul, one_smul]

theorem ideal_finrank_bound [alg_closed_char_zero_with_transcendental_ext k F] (hL : conjecture_bundle_reduced_basis_valuation) (D : divisor_data k F) :
    (finrank k (bounded_element_submodule k D) : ℤ) ≤ max (D.degree_2 + 1) 0 := by
  rcases lt_or_ge D.degree_2 0 with h | h
  · rw [hL.neg_degree_trivial k F D h]
    simp
  · exact (hL.rank_upper_bound_2 k F D h).trans (le_max_left _ _)

end bounded_height_framework.reduced_basis_valuation.Pair.submodule_rank_nullity_projections
