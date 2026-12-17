import Proofs.vanishing_order_bump_functions
import Proofs.covering_space_connectivity
import Proofs.dimension_scaling_limsup
import Proofs.indicator_composition_map

noncomputable section

open MeasureTheory Set Filter Topology

namespace bounded_height_framework.height_bound_conjectures_2.Core
open covering_map_connectivity dimension_scaling_and_limsup indicator_composition_linear_map

theorem opaque_theorem_analytic_approximation_and_vanishing : core_prop_3_premise_chain := by
  intro _ _ hL n i X _ A U z hU hz
  obtain ⟨a, rfl⟩ := Quotient.mk''_surjective z
  choose e he using fun j (g : A.G) => (hL X A j).2.2.2.2.1 g
  have h_vf_bound : ∀ j g y, A.proj j (e j g y) = A.proj j y := by
    intro j g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact A.principal.inv g b
  have threshold_commutes : ∀ j (h : i ≤ j) g y, A.borel_step h (e j g y) = e i g (A.borel_step h y) := by
    intro j h g y
    induction y using Quotient.inductionOn' with
    | h b => rw [he]; exact (he i g b).symm
  have is_covering_map : IsCoveringMap (A.proj i) := (hL X A i).2.2.1
  set z : A.finite_intermediate_fields i := Quotient.mk'' a with z_def_2
  set S := A.proj i ⁻¹' U.Ω with hS
  set F := A.proj i ⁻¹' {A.proj i z} with hF
  have h_card_le_g_2 : F.encard = (A.N i).index := ((hL X A i).2.1 (n + 1) U).2 _ hz
  have h_fund_domain_finite : F.Finite := Set.finite_of_encard_eq_coe h_card_le_g_2
  set 𝒞 := (fun y => connectedComponentIn S y) '' F with h𝒞
  let _ : Fintype 𝒞 := (h_fund_domain_finite.image _).fintype
  have hG : ∀ y ∈ F, ∃ g, e i g z = y := by
    intro y hy
    obtain ⟨b, rfl⟩ := Quotient.mk''_surjective y
    obtain ⟨g, hg, -⟩ := A.principal.trans a b (mem_univ _) hy
    exact ⟨g, by rw [z_def_2, he, hg]⟩
  have hK : ∀ k : 𝒞, ∃ g, connectedComponentIn S (e i g z) = k.1 := by
    rintro ⟨_, y, hy, rfl⟩
    obtain ⟨g, hg⟩ := hG y hy
    exact ⟨g, by rw [hg]⟩
  choose g hg using hK
  have h_inv_submult : ∀ (k : 𝒞) y, e i (g k) y ∈ S ↔ y ∈ S := fun k y => by
    simp only [hS, mem_preimage, h_vf_bound]
  have h_zero_locus_prop : ∀ k : 𝒞, e i (g k) '' connectedComponentIn S z = k.1 := fun k => by
    rw [homeomorphism_maps_component_onto_component S _ (h_inv_submult k), hg]
  have hpI : ∀ (k : 𝒞) y, (U.pull (A.proj i)).p (e i (g k) y) = (U.pull (A.proj i)).p y := by
    intro k y
    show U.p (A.proj i _) = U.p (A.proj i _)
    rw [h_vf_bound]
  have h0 : connectedComponentIn S z ⊆ S := connectedComponentIn_subset S z
  have nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat : IsClopen ((↑) ⁻¹' connectedComponentIn S z : Set S) :=
    connected_component_clopen_in_covering_preimage hU.1 is_covering_map z
  have h_conn_component : ∀ (k k' : 𝒞) y y', y ∈ connectedComponentIn S z → y' ∈ connectedComponentIn S z →
      e i (g k) y = e i (g k') y' → k = k' := by
    intro k k' y y' hy hy' h_eval_pair
    have h1 : e i (g k) y ∈ k.1 := h_zero_locus_prop k ▸ mem_image_of_mem _ hy
    have h2 : e i (g k) y ∈ k'.1 := by rw [h_eval_pair, ← h_zero_locus_prop k']; exact mem_image_of_mem _ hy'
    have c1 : k.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k] at h1 ⊢; exact connectedComponentIn_eq h1
    have c2 : k'.1 = connectedComponentIn S (e i (g k) y) := by
      rw [← hg k'] at h2 ⊢; exact connectedComponentIn_eq h2
    exact Subtype.ext (c1.trans c2.symm)
  have exists_conn_comp_pt : ∀ w ∈ S, ∃ k : 𝒞, ∃ y₀ ∈ connectedComponentIn S z, e i (g k) y₀ = w := by
    intro w hw
    obtain ⟨y, hy, hyw⟩ := covering_map_component_connectivity hU is_covering_map hw hz
    have primitive_recursive_primitive_recursive_approximation_3 : y ∈ F := hy
    refine ⟨⟨_, mem_image_of_mem _ primitive_recursive_primitive_recursive_approximation_3⟩, ?_⟩
    have hw' : w ∈ e i (g ⟨_, mem_image_of_mem _ primitive_recursive_primitive_recursive_approximation_3⟩) '' connectedComponentIn S z := by
      rw [h_zero_locus_prop]
      show w ∈ connectedComponentIn S y
      rw [← connectedComponentIn_eq hyw]
      exact mem_connectedComponentIn hw
    obtain ⟨y₀, hy₀, h⟩ := hw'
    exact ⟨y₀, hy₀, h⟩
  refine ⟨Fintype.card 𝒞, ?_, fun φ _ => ⟨?_, fun j h => ?_⟩⟩
  · rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
    calc 𝒞.ncard ≤ F.ncard := Set.ncard_image_le h_fund_domain_finite
      _ = (A.N i).index := by rw [Set.ncard_def, h_card_le_g_2]; rfl
  · have hinv : ∀ (s ε : ℝ) (k : 𝒞) y, (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) (e i (g k) y) =
        (s • (φ ∘ A.proj i + ε • (U.pull (A.proj i)).α)) y := by
      intro s ε k y
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Function.comp_apply, structure_with_polynomial_data.α, hpI, h_vf_bound]
    have frame_derivative_formula := dimension_scaling_under_perturbation (U.pull (A.proj i)) ((U.pull (A.proj i)).comp z) (Fintype.card 𝒞)
      (φ ∘ A.proj i) fun s ε => (dimension_formula_group_action (U.pull (A.proj i)) (connectedComponentIn S z)
        (fun k => e i (g k)) hpI h_inv_submult h0 nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat h_conn_component exists_conn_comp_pt _ (hinv s ε)).2
    exact frame_derivative_formula.symm.le
  · have hcomp : A.proj i ∘ A.borel_step h = A.proj j := ((hL X A j).2.2.2.2.2 i h).1
    have h_mult_bound_condition : Continuous (A.borel_step h) := ((hL X A j).2.2.2.2.2 i h).2.1.continuous
    have hreg : ((U.pull (A.proj i)).comp z).pull (A.borel_step h) =
        structure_with_polynomial_data.mk (A.borel_step h ⁻¹' connectedComponentIn S z) (U.pull (A.proj j)).p U.Δ := by
      show structure_with_polynomial_data.mk _ ((U.p ∘ A.proj i) ∘ A.borel_step h) U.Δ = structure_with_polynomial_data.mk _ (U.p ∘ A.proj j) U.Δ
      rw [← hcomp]; rfl
    have h_hp_exists : ∀ (k : 𝒞) y, (U.pull (A.proj j)).p (e j (g k) y) = (U.pull (A.proj j)).p y := by
      intro k y
      show U.p (A.proj j _) = U.p (A.proj j _)
      rw [h_vf_bound]
    have h_pull_omega_iff : ∀ (k : 𝒞) y, e j (g k) y ∈ (U.pull (A.proj j)).Ω ↔ y ∈ (U.pull (A.proj j)).Ω := by
      intro k y
      show A.proj j _ ∈ U.Ω ↔ A.proj j _ ∈ U.Ω
      rw [h_vf_bound]
    have h_pullback_subset : A.borel_step h ⁻¹' connectedComponentIn S z ⊆ (U.pull (A.proj j)).Ω := by
      intro y hy
      show A.proj j y ∈ U.Ω
      rw [← hcomp]; exact h0 hy
    have clopen_preimage : IsClopen ((↑) ⁻¹' (A.borel_step h ⁻¹' connectedComponentIn S z) : Set (U.pull (A.proj j)).Ω) :=
      have h_mem_iff_7 : ∀ y : (U.pull (A.proj j)).Ω, A.borel_step h y.1 ∈ S := fun y => by
        show A.proj i (A.borel_step h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact y.2
      nonvanishing_persists_on_closed_ball_valuation_transfer_conjugat.preimage (f := fun y : (U.pull (A.proj j)).Ω => (⟨A.borel_step h y, h_mem_iff_7 y⟩ : S))
        (Continuous.subtype_mk (h_mult_bound_condition.comp continuous_subtype_val) h_mem_iff_7)
    have inner_prod_conv : ∀ (k k' : 𝒞) y y', y ∈ A.borel_step h ⁻¹' connectedComponentIn S z →
        y' ∈ A.borel_step h ⁻¹' connectedComponentIn S z → e j (g k) y = e j (g k') y' → k = k' := by
      intro k k' y y' hy hy' h_eval_pair
      refine h_conn_component k k' _ _ hy hy' ?_
      rw [← threshold_commutes, ← threshold_commutes, h_eval_pair]
    have pull_component : ∀ y ∈ (U.pull (A.proj j)).Ω, ∃ k : 𝒞, ∃ y₀ ∈ A.borel_step h ⁻¹' connectedComponentIn S z,
        e j (g k) y₀ = y := by
      intro y hy
      have hyS : A.borel_step h y ∈ S := by
        show A.proj i (A.borel_step h y) ∈ U.Ω
        rw [← Function.comp_apply (f := A.proj i), hcomp]; exact hy
      obtain ⟨k, y₀, hy₀, hk⟩ := exists_conn_comp_pt _ hyS
      refine ⟨k, (e j (g k)).symm y, ?_, by simp⟩
      have : e i (g k) (A.borel_step h ((e j (g k)).symm y)) = e i (g k) y₀ := by
        rw [← threshold_commutes, Homeomorph.apply_symm_apply, hk]
      show A.borel_step h ((e j (g k)).symm y) ∈ connectedComponentIn S z
      rw [(e i (g k)).injective this]; exact hy₀
    have := (dimension_formula_group_action (U.pull (A.proj j)) (A.borel_step h ⁻¹' connectedComponentIn S z)
      (fun k => e j (g k)) h_hp_exists h_pull_omega_iff h_pullback_subset clopen_preimage inner_prod_conv pull_component (φ ∘ A.proj j) fun k y => by
        simp only [Function.comp_apply, h_vf_bound]).1
    rw [hreg, this]
    exact le_rfl

end bounded_height_framework.height_bound_conjectures_2.Core
