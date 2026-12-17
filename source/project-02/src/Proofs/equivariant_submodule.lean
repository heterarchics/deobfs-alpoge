import Proofs.moduli_field_invariant

noncomputable section

namespace bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.equivariant_submodule_frame_properties

open bounded_height_framework.reduced_basis_valuation

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def filter_structure_shift_lift_convexity (V : Submodule Ω F) : Prop :=
  ∀ (j : F ≃+* F) (σ : Ω ≃ₐ[ℂ] Ω), (∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)) →
    ∀ v ∈ V, j v ∈ V

theorem equivariant_submodule_separating (h_deformation : Submodule.span Ω (galois_invariant_subfield Ω F : Set F) = ⊤)
    {V W : Submodule Ω F} (hV : filter_structure_shift_lift_convexity V) {v : F} (frame_derivative_formula : v ∈ V) (h_t_sub : v ∉ W) :
    ∃ w ∈ galois_invariant_subfield Ω F, w ∈ V ∧ w ∉ W := by
  classical
  let comb : (galois_invariant_subfield Ω F →₀ Ω) →ₗ[Ω] F :=
    Finsupp.linearCombination Ω (fun u : galois_invariant_subfield Ω F => (u : F))
  have hex : ∃ n, ∃ c : galois_invariant_subfield Ω F →₀ Ω, c.support.card = n ∧ comb c ∈ V ∧ comb c ∉ W := by
    have hv' : v ∈ Submodule.span Ω (Set.range fun u : galois_invariant_subfield Ω F => (u : F)) := by
      rw [Subtype.range_coe_subtype]
      exact h_deformation ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hv'
    have h_s_c_ne_zero : comb c = v := by rw [← hc, Finsupp.linearCombination_apply]
    exact ⟨_, c, rfl, h_s_c_ne_zero ▸ frame_derivative_formula, h_s_c_ne_zero ▸ h_t_sub⟩
  obtain ⟨c, derivation_valuation_transfer_from_hypotheses, c_in_span, s_comp_c_eq⟩ := Nat.find_spec hex
  have exists_orthogonal_nilpotent_element : ∀ e : galois_invariant_subfield Ω F →₀ Ω, e.support.card < Nat.find hex → comb e ∈ V →
      comb e ∈ W := fun e he h_intro_97 => by
    by_contra euler_eval_in_span
    exact Nat.find_min hex he ⟨e, rfl, h_intro_97, euler_eval_in_span⟩
  obtain ⟨u₀, h_u0_le_u⟩ : c.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    rintro rfl
    exact s_comp_c_eq (by rw [map_zero]; exact W.zero_mem)
  have hc₀ : c u₀ ≠ 0 := Finsupp.mem_support_iff.1 h_u0_le_u
  set b := (c u₀)⁻¹ • c with hb
  have hbs : b.support = c.support := Finsupp.support_smul_eq (inv_ne_zero hc₀)
  have le_valuation_subring : comb b ∈ V := by rw [hb, map_smul]; exact V.smul_mem _ c_in_span
  have h_presheaf_map_2 : comb b ∉ W := by
    rw [hb, map_smul]
    intro h
    apply s_comp_c_eq
    have := W.smul_mem (c u₀) h
    rwa [smul_smul, mul_inv_cancel₀ hc₀, one_smul] at this
  have hb₁ : b u₀ = 1 := by simp [hb, hc₀]
  clear_value b
  refine ⟨comb b, ?_, le_valuation_subring, h_presheaf_map_2⟩
  intro j σ hj
  have hact : ∀ e : galois_invariant_subfield Ω F →₀ Ω,
      j (comb e) = comb (e.mapRange σ (map_zero σ)) := fun e => by
    simp only [comb, Finsupp.linearCombination_apply]
    rw [map_finsuppSum, Finsupp.sum_mapRange_index
      (h := fun (i : galois_invariant_subfield Ω F) (a : Ω) => a • (i : F)) fun _ => zero_smul Ω _]
    refine Finsupp.sum_congr fun u _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, hj, u.2 j σ hj]
  set d := b.mapRange σ (map_zero σ) - b with hd
  have h_d_expand : ∀ u, d u = σ (b u) - b u := fun u => by simp [hd]
  have hdb : ∀ u, b u = 0 → d u = 0 := fun u h => by rw [h_d_expand, h, map_zero, sub_zero]
  have derivation_comb_zero : comb d = j (comb b) - comb b := by rw [hd, map_sub, hact]
  clear_value d
  have h_derivative_2 : comb d ∈ V := derivation_comb_zero ▸ V.sub_mem (hV j σ hj _ le_valuation_subring) le_valuation_subring
  have hlt : ∀ e : galois_invariant_subfield Ω F →₀ Ω, ∀ u ∈ b.support, e.support ⊆ b.support.erase u →
      e.support.card < Nat.find hex := fun e u hu he => by
    rw [← derivation_valuation_transfer_from_hypotheses, ← hbs]
    exact (Finset.card_le_card he).trans_lt (Finset.card_erase_lt_of_mem hu)
  have total_degree_le_n : comb d ∈ W := by
    refine exists_orthogonal_nilpotent_element d (hlt d u₀ (hbs ▸ h_u0_le_u) fun u hu => ?_) h_derivative_2
    rw [Finsupp.mem_support_iff] at hu
    refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (hdb u h)⟩
    rintro rfl
    exact hu (by rw [h_d_expand, hb₁, map_one, sub_self])
  have moller_character_formula : d = 0 := by
    by_contra kernel_nonzero
    obtain ⟨u₁, hu₁⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.2 kernel_nonzero
    have hd₁ : d u₁ ≠ 0 := Finsupp.mem_support_iff.1 hu₁
    set e := b - (b u₁ / d u₁) • d with he
    have hce : comb e = comb b - (b u₁ / d u₁) • comb d := by rw [he, map_sub, map_smul]
    have h_e_decomposition : ∀ u, e u = b u - b u₁ / d u₁ * d u := fun u => by simp [he]
    clear_value e
    have h_intro_97 : comb e ∈ V := by
      rw [hce]
      exact V.sub_mem le_valuation_subring (V.smul_mem _ h_derivative_2)
    have euler_eval_in_span : comb e ∈ W := by
      have h_u_in_support : u₁ ∈ b.support := Finsupp.mem_support_iff.2 fun h => hd₁ (hdb u₁ h)
      refine exists_orthogonal_nilpotent_element e (hlt e u₁ h_u_in_support fun u hu => ?_) h_intro_97
      rw [Finsupp.mem_support_iff] at hu
      have hu' := h_e_decomposition u
      refine Finset.mem_erase.2
        ⟨?_, Finsupp.mem_support_iff.2 fun h => hu (by rw [hu', h, hdb u h]; ring)⟩
      rintro rfl
      exact hu (by rw [hu', div_mul_cancel₀ _ hd₁, sub_self])
    apply h_presheaf_map_2
    have : comb b = comb e + (b u₁ / d u₁) • comb d := by
      rw [hce, sub_add_cancel]
    rw [this]
    exact W.add_mem euler_eval_in_span (W.smul_mem _ total_degree_le_n)
  have : j (comb b) - comb b = 0 := by rw [← derivation_comb_zero, moller_character_formula, map_zero]
  exact sub_eq_zero.1 this

end bounded_height_framework.reduced_basis_valuation.injective_nonzero_galois_stable.equivariant_submodule_frame_properties
