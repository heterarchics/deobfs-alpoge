import Proofs.k_data_frame_bundle
import Proofs.derivation_approximation
import Proofs.valuation_subring_integrality_2

set_option autoImplicit false
namespace ideal_saturation_main_theorems.K.valuation_compatibility_implication
open derivation_approximation_framework derivation_approximation_framework.dvr_prime_ideal_valuation
open MvPolynomial IntermediateField Set matrix_entries_are_polynomials_of_bounded_degree

theorem opaque_implication_from_three_hypotheses (power_sum_product_bound : derivation_approximation_framework.steinberg_definition) (un : derivation_approximation_framework.valuation_ring_special_element_existence) (cylinder_indicator : derivation_approximation_framework.valuation_ring_derivation_extension_derivation_approximation_framework) : ideal_saturation_main_theorems.K.valuation_subring_compatibility_derivation_valuation_framework := by
  intro k _ _ Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D₀ pair_zero_eq_eq tb G_composition ge O o d n L _ _ _ _ ι P T
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have := fg_top_iff.1 pair_zero_eq_eq
  have := fg_top_iff.1 G_composition.fg
  obtain ⟨-, -, -, p1, p2, -⟩ := power_sum_product_bound.2 Ω R G_composition.fg ge L (Fin (n + 1)) ι P
  have h_shift_le_out : IsTranscendenceBasis k (Z t y ι) := by
    have := (tb.sumElim_comp (p1 κ y G_composition.tb)).comp_equiv (Equiv.sumComm τ _)
    have e : Z t y ι = Sum.elim (fun p : Fin (n + 1) × κ => ι p.1 (y p.2)) (algebraMap Ω L ∘ t) ∘ Equiv.sumComm τ (Fin (n + 1) × κ) := funext fun x => by cases x <;> rfl
    rw [e]
    exact this
  have nat_equiv_unit_finsupp : ∀ i x, Z t y ι (Sum.map id (Prod.mk i) x) = (ι i).restrictScalars k (Sum.elim (algebraMap Ω R ∘ t) y x) := fun i x => by
    cases x
    exacts [((ι i).commutes _).symm, rfl]
  obtain ⟨⟨h, h1, h2, h3⟩, primrec_snd_unpair⟩ := un k R (fg_top_iff.2 (Algebra.EssFiniteType.comp k Ω R)) _ O _ _ d
  refine ⟨fun A _ f H => ?_, fun u W w D F a => ?_⟩
  · obtain ⟨B, _, Φ, M, s, j, s1, s2⟩ := to_function ι p2
    have := one_2 (ι := fun i => (ι i).restrictScalars k) (e := fun i => Sum.map id (Prod.mk i)) (o' := .inl o) (φ := Sum.map id Prod.snd) (s := fun i => s i) (x := ∑ a, ∏ i, s i (f a i))
      (ρ := eval₂Hom ((s 0).comp (algebraMap k R)) (Sum.elim (fun a => s 0 (algebraMap Ω R (t a))) fun p => s p.1 (y p.2))) d.1 h_shift_le_out.1 (gauss_weighted_transform d.2.1 d.2.2) (fun _ => rfl) nat_equiv_unit_finsupp
      (fun _ x => by cases x <;> rfl) j s1 s2
      (fun Q => (map_eval₂Hom _ _ Φ Q).trans (eval₂Hom_congr (RingHom.ext fun c => (s1 0 _).trans (((ι 0).restrictScalars k).commutes c))
        (funext fun x => by cases x; exacts [(s1 0 _).trans ((ι 0).commutes _), s1 _ _]) rfl))
      (fun Q => (map_eval₂Hom _ _ M Q).trans (eval₂Hom_congr (RingHom.ext fun c => s2 0 _) (funext fun x => by cases x; exacts [s2 0 _, s2 _ _]) rfl))
      h1 h2 (fun V g => h3 V ⟨d.1, g.1, fun Q a b => g.2 Q (Q_to_B a b)⟩)
      (sum_mem fun a _ => prod_mem fun i _ => Subring.subset_closure (mem_iUnion_of_mem i (mem_range_self (f := s i) _))) fun W g c => by
        simp only [map_sum, map_prod, s1]
        exact H W ⟨⟨h_shift_le_out, g.1, fun Q a b => g.2 Q (Q_to_B a b)⟩, c⟩
    simpa only [map_sum, map_prod, s2] using this
  obtain ⟨θ, χ, prod_type_decidable, c1, c2, matrix_divisibility_implies_subspace_preservation, four_element_fin_vector⟩ := primrec_snd_unpair u
  refine fun z _ => tow (k := k) (S := range (Z t y ι)) (θ := fun i => ι i θ) (p := fun z => z ∈ W → D a z ∈ W)
    (fun z m => (gauss_weighted_transform w.1.2.1 w.1.2.2).shift_deriv (h_shift_le_out.1.ne_zero _) (D a) (fun j => by rw [F.dual]; split_ifs; exacts [one_mem _, zero_mem _]) m) (fun i E l b => ?_) z
    (all 0 P.1 prod_type_decidable (fun i x => subset_adjoin _ _ (.inl ⟨_, nat_equiv_unit_finsupp i x⟩)) (fun i => subset_adjoin _ _ (.inr ⟨i, rfl⟩)) z)
  have le : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) ≤ E.comap ((ι i).restrictScalars k) := adjoin_le_iff.2 (range_subset_iff.2 fun x => l (subset_adjoin _ _ ⟨_, nat_equiv_unit_finsupp i x⟩))
  let g : adjoin k (range (Sum.elim (algebraMap Ω R ∘ t) y)) →+* E := ((ι i : R →+* L).comp (algebraMap _ R)).codRestrict E fun x => le x.2
  have ev : ∀ q, Polynomial.aeval (ι i θ) (Polynomial.map g q) = ι i (Polynomial.aeval θ q) := fun q =>
    (Polynomial.eval₂_map g (algebraMap E L) _).trans (Polynomial.hom_eval₂ q (algebraMap _ R) (ι i : R →+* L) θ).symm
  rw [← w.2 i] at matrix_divisibility_implies_subspace_preservation four_element_fin_vector
  exact cylinder_indicator E L W (ι i θ) (χ.map g) ((D a).restrictScalars ℤ) ⟨c1.map g, by rw [ev, c2, map_zero], fun m => by rw [Polynomial.coeff_map]; exact matrix_divisibility_implies_subspace_preservation m, by
    rw [Polynomial.derivative_map, ev]
    exact (swap_sum_components W (ι i : R →+* L)).eq_one_iff_eq_one.1 four_element_fin_vector⟩ (by rintro _ ⟨x, rfl⟩; exact b x x.2)

end ideal_saturation_main_theorems.K.valuation_compatibility_implication

theorem ideal_saturation_main_theorems.K.k_data_bundle_implies_opaque_conclusion : ideal_saturation_main_theorems.K.k_data_bundle_structure → ideal_saturation_main_theorems.K.valuation_subring_compatibility_derivation_valuation_framework := fun o => ideal_saturation_main_theorems.K.valuation_compatibility_implication.opaque_implication_from_three_hypotheses o.pow o.galois_fixed_matrix_entries o.eta
