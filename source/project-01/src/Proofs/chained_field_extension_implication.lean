import Proofs.irreducibility_framework
import Proofs.derivation_adjoin_fraction

set_option autoImplicit false
noncomputable section
namespace ideal_saturation_main_theorems
open Set derivation_frame_existence

theorem chained_implication : auxiliary_data_spectral_sl2_analytic → extension_to_algebraically_closed → proliferation_functoriality → valuation_membership_over_complex → valuation_membership_alg_closed := by
  intro _ cast_to_complex sum_is_type_fn matrix_product_identity_with_ratios k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ hk σ J J' H _ _ _ κ _ u u' θ ϑ ν G G' P M a b B hp hs hB hf h0
  obtain ⟨L, _, _, j, δ', hb', hj, hd, top, nm, ga⟩ := cast_to_complex k E p _ δ₀ hb
  let A' : Subalgebra ℂ L := Algebra.adjoin ℂ (range fun i => j (y i))
  have io : ∀ x ∈ A, j x ∈ A' := fun x hx => derivation_adjoin_fraction_ring.carlson_lucks_image_in_E j hj (fun i => (y i : E)) x (hr.gen.le hx)
  let alg_hom_to_integral_closure : A →+* A' := (j.comp (A.val : A →+* E)).codRestrict A' fun x => io x x.2
  have scalar_mul_filtration_step : ∀ c, ∀ x ∈ A', δ' c x ∈ A' := fun c => derivation_adjoin_fraction_ring.composition_bound (δ' c) (by
    rintro _ ⟨i, rfl⟩
    exact (hd c _).symm ▸ io _ (hr.keep c _ (y i).2))
  let h_derivation_def : Fin p → Derivation ℂ A' A' := fun c => derivation_adjoin_fraction_ring.derivation_restrict_to_subalgebra_derivation_adjoin_fraction_ring A' (δ' c) (scalar_mul_filtration_step c)
  have _i := hr.lift_fraction_ring
  have hr' : fraction_ring_subalgebra_with_derivations (fun i => (alg_hom_to_integral_closure (τ i) : L)) δ' (fun i => (alg_hom_to_integral_closure (y i) : L)) A' :=
    ⟨rfl, derivation_adjoin_fraction_ring.lift_fraction_ring j A _ io top, by
      rintro _ ⟨i, rfl⟩
      obtain ⟨l, hl⟩ := hr.mem ⟨i, rfl⟩
      exact ⟨l, congrArg j hl⟩, scalar_mul_filtration_step⟩
  let res : (A' →ₐ[ℂ] ℂ) → A →ₐ[k] ℂ := fun φ => ⟨(φ : A' →+* ℂ).comp alg_hom_to_integral_closure, fun c =>
    (congrArg φ (Subtype.ext (hj c) : alg_hom_to_integral_closure (algebraMap k A c) = algebraMap ℂ A' (algebraMap k ℂ c))).trans (φ.commutes _)⟩
  obtain ⟨s1, s2, main_theorem_chain_2_main_implication_chains⟩ := sum_is_type_fn k ℂ A A' J J' σ p u u' θ ϑ ν alg_hom_to_integral_closure δ h_derivation_def G G' P res (fun _ _ => rfl)
    (fun c x => Subtype.ext ((hd c x).trans (congrArg j (hδ c x).symm))) hs
  obtain ⟨h₀, hM, hu⟩ := h0
  obtain ⟨n, π', hπ, hO⟩ := matrix_product_identity_with_ratios L p m A' (fun i => alg_hom_to_integral_closure (τ i)) δ' h_derivation_def (fun i => alg_hom_to_integral_closure (y i)) hb' hr' (fun _ _ => rfl) σ J J' H κ u u' θ ϑ ν
    (span_2 alg_hom_to_integral_closure G) (span_2 alg_hom_to_integral_closure G') (P.span_2 alg_hom_to_integral_closure) (fun h => (M h).map alg_hom_to_integral_closure) (fun h => alg_hom_to_integral_closure ∘ a h) (fun h => alg_hom_to_integral_closure (b h)) B hp s1
    (fun φ => by rw [s2]; exact hB (res φ)) (fun h => main_theorem_chain_2_main_implication_chains _ _ _ _ (hf h))
    ⟨h₀, by rw [hM]; exact Matrix.map_one _ (map_zero _) (map_one _), hu.map alg_hom_to_integral_closure⟩
  have on : ∀ i, ((one_2 (fun i => alg_hom_to_integral_closure (τ i)) i : A') : L) = j (one_2 τ i : A) := fun i => by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact (map_one j).symm
  have sp : ∀ I, π' I ∈ Submodule.span ℂ (range j) := fun I => nm _ fun O ho hs => by
    have index_three : (b h₀ : E) ≠ 0 := (hu.map (A.val : A →+* E)).ne_zero
    have h1 := hO O ho h₀ (fun β => hs ⟨_, rfl⟩) ((derivation_adjoin_fraction_ring.val_surjective_onto_L O).2
      ⟨(map_ne_zero j).2 index_three, hs ⟨_, rfl⟩, hs ⟨(b h₀ : E)⁻¹, map_inv₀ j _⟩⟩) 0 I
    have e : (fun (t : Fin n) c => (((M h₀).map alg_hom_to_integral_closure (I t) c : A') : L)) = fun t c => if I t = c then (1 : L) else 0 := by
      funext t c
      rw [hM, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_apply]
      split_ifs <;> rfl
    have h2 : (1 : L) * rel_prod_x π' (fun (t : Fin n) c => (((M h₀).map alg_hom_to_integral_closure (I t) c : A') : L)) ∈ O := h1
    rw [one_mul, e, rel_prod_x, derivation_adjoin_fraction_ring.kronecker_delta_sum_picks_term] at h2
    exact h2
  obtain ⟨q, c, x, hc, hx⟩ := derivation_adjoin_fraction_ring.dehomogenization j hj π' sp
  obtain ⟨l, hl⟩ : ∃ l, x l ≠ 0 := by
    by_contra n
    refine hπ (funext fun I => (hx I).trans (Finset.sum_eq_zero fun l _ => ?_))
    rw [not_not.1 (not_exists.1 n l), Pi.zero_apply, map_zero, smul_zero]
  refine ⟨n, x l, hl, fun O ho h ha ratio_le_sum_cross i I => ?_⟩
  obtain ⟨O', ho', cm, log2_color_count⟩ := ga O ho
  have up : ∀ z ∈ O, j z ∈ O' := fun z hz => ValuationSubring.mem_comap.1 (cm.symm ▸ hz)
  obtain ⟨v0, v1, v2⟩ := (derivation_adjoin_fraction_ring.val_surjective_onto_L O).1 ratio_le_sum_cross
  have h1 := hO O' ho' h (fun β => up _ (ha β)) ((derivation_adjoin_fraction_ring.val_surjective_onto_L O').2
    ⟨(map_ne_zero j).2 v0, up _ v1, (map_inv₀ j (b h : E)) ▸ up _ v2⟩) i I
  refine log2_color_count q c (fun l => (one_2 τ i : A) * rel_prod_x (x l) fun t c => (M h (I t) c : E)) hc ?_ l
  rw [on, show π' = _ from funext hx] at h1
  exact derivation_adjoin_fraction_ring.aeval_linear j c x (one_2 τ i : A) (fun t c => (M h (I t) c : E)) ▸ h1

end ideal_saturation_main_theorems
