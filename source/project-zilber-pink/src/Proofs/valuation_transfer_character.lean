import Proofs.coordinate_ring_generators
import Proofs.galois_descent_etale

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
open Matrix MvPolynomial NumberField almost_complex_lattice_automorphic.matrix_degree_bounded Subring arithmetic_data_bundle_integral_extension_automorphism existence_large_set
variable {D : data_bundle_almost_complex_lattice_automorphic} {C : D.galois_descent_data_approximation_admissibility} {s : CoefficientData} {K : filtration_structure_filtration_weight_decomposition} {W : arithmetic_data_bundle_integral_extension_automorphism D C s K} {p : ℕ} [hp : Fact p.Prime] {v : transcendental_witness p} {𝓗 : Set (sq_matrix D.n ℚ)}
  {l N e M M' : ℕ} {H : frobenius_lift_framework.graded_structure s.N l} {R R' U B Z : Type} [CommRing R] [CommRing R'] [CommRing U] [CommRing B] [CommRing Z]
  {δ : W.quaternion_structure v M R} {a : refined_local_solution_data v C s M} {ι₀ : R →+* a.R} {δ' : W.quaternion_structure v M' R'} {x : a.R →+* v.V} {y : vec_2 D.n ℝ}
  {E : Matrix (Fin s.N) (Fin D.n) ℂ} {i : Fin (C.r 3)} {f : Fin (C.r 3) → a.R}

theorem p_is_unit {k : Type} [Field k] [CharZero k] : IsUnit (p : k) := (Nat.cast_ne_zero.2 hp.out.ne_zero).isUnit
theorem computable_pred_nat_dvd (h : ∀ r, ¬ (p : a.R) ∣ r → ∃ x y E, a.is_pull_family x y E ∧ IsUnit (x r)) (k : ℕ) (r)
    (u : ∀ x y E, a.is_pull_family x y E → (x r : ℂ) / p ^ k ∈ v.V) : (p : a.R) ^ k ∣ r := by
  have p0 : (p : ℂ) ≠ 0 := p_is_unit.ne_zero
  induction k generalizing r with
  | zero => simp
  | succ k ih =>
    obtain ⟨r, rfl⟩ : (p : a.R) ∣ r := by_contra fun n => by
      obtain ⟨x, y, E, o, i⟩ := h r n
      rw [show x r = p * (p ^ k * ⟨_, u x y E o⟩) from Subtype.ext (by simp; field_simp; ring)] at i
      exact v.lt.ne ((v.V.valuation_eq_one_iff _).1 (isUnit_of_mul_isUnit_left i))
    exact pow_succ' (p : a.R) k ▸ mul_dvd_mul_left _ (ih r fun x y E o => by convert u x y E o using 1; simp; field_simp; ring)
omit hp in
theorem integral_element_in_v (b : 𝓞 K) : ((b : K) : ℂ) ∈ v.V :=
  let ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 ((b.isIntegral_coe.map K.val.toRingHom.toIntAlgHom).tower_top (A := v.V))
  (show w.1 = (b : K) from e) ▸ w.2
theorem composition_derivation_transfer_character_space (hs : compatibility_condition_extension_data_boundedness a δ ι₀) (o : a.is_pull_family x y E) : W.triplet_structure y ((orbit_embedding v (x.comp ι₀)).comp δ.φ) := ((hs.on x y E).1 o).1.lift_zmod_equidistribution_approximation δ.left_right_mul.le
variable (A : W.main_axioms_valuation_subring_equivalence H N)
theorem evaluation_equals_embedding (hs : compatibility_condition_extension_data_boundedness a δ ι₀) (o : a.is_pull_family x y E) (b : 𝓞 K) : (x (ι₀ (δ.φ (cod_restrict_ring_hom A _ b))) : ℂ) = (b : K) :=
  (composition_derivation_transfer_character_space hs o _).is_lift_unique (A.relation_kappa_a (composition_derivation_transfer_character_space hs o).lift_zero_mem b)
theorem relation_zero_one (hf : ∀ l, f l * ι₀ (δ.φ (element_of_S_j A _ i)) = ι₀ (δ.φ (element_of_S_j A _ l))) : f (W.i δ.j) * ι₀ (δ.φ (element_of_S_j A _ i)) = 1 := by
  rw [hf, coordinate_function_at_index_is_one, map_one, map_one]
theorem property_derivation_transfer_character_space {b : refined_local_solution_data v C s 3} {ι : R →+* b.R} {f : Fin (C.r 3) → b.R} (hf : ∀ l, f l * ι (δ.φ (element_of_S_j A _ i)) = ι (δ.φ (element_of_S_j A _ l))) (r : R) :
    is_algebraic_over_subring_closure_adic_valuation_splitting b f (ι r) := fun F _ _ z => by
  set L := Subring.closure (z '' (Set.range f ∪ {c | ∀ i, b.d i c = 0}))
  let k : Subfield F := { (Subalgebra.algebraicClosure L F).toSubring with inv_mem' := fun _ h => IsAlgebraic.inv h }
  have inv_apply_2 : ∀ a c, a * c = 1 → z c ∈ k → z a ∈ k := fun a c u w =>
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, u, map_one] : z a * z c = 1) ▸ inv_mem w
  have derive_transcendence_axioms_from_chain : ∀ l, z (f l) ∈ k := fun l => isAlgebraic_algebraMap (⟨_, subset_closure ⟨_, .inl ⟨l, rfl⟩, rfl⟩⟩ : L)
  have m := subring_contains_all_elements A (T := k.toSubring.comap ((z.comp ι).comp δ.φ)) (fun a c u => inv_apply_2 _ _ (by rw [← map_mul, ← map_mul, u, map_one, map_one]))
    (fun a => (a.isIntegral.map_of_comp_eq (Int.castRingHom L) (((z.comp ι).comp δ.φ).comp (cod_restrict_ring_hom A _)) (RingHom.ext_int _ _)).isAlgebraic)
    fun l => show z _ ∈ k from hf l ▸ map_mul z _ _ ▸ mul_mem (derive_transcendence_axioms_from_chain l) (inv_apply_2 _ _ (by rw [mul_comm, hf, coordinate_function_at_index_is_one, map_one, map_one]) (derive_transcendence_axioms_from_chain _))
  have : Algebra.IsAlgebraic L (Subalgebra.algebraicClosure L F) := ⟨fun x => (isAlgebraic_algHom_iff (Subalgebra.val _) Subtype.val_injective).1 x.2⟩
  exact IsIntegral.trans_isAlgebraic L (S := Subalgebra.algebraicClosure L F) (integral_from_etale_map δ.to_onnf_abbrev.1 (z.comp ι) k
    (fun _ => eval₂_mem (s := k.toSubring.comap (z.comp ι)) (fun _ _ => intCast_mem _ _) fun _ => m _) r)
variable (V : W.valuation_subring_properties N v) (sat : localization_property) (hs : compatibility_condition_extension_data_boundedness a δ ι₀)
include V sat hs
theorem unit_from_trivial_valuation {b : 𝓞 K} (h : v.V.valuation (b : K) = 1) : IsUnit (ι₀ (δ.φ (cod_restrict_ring_hom A _ b))) := by
  have := a.exists_compl_x
  have n : ((b : K) : ℂ) ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, u⟩ := V.pr.2.2.2 _ (inv_mem (b : K).2) ((v.V.valuation_le_one_iff _).1 (by simp [h]))
  refine isUnit_of_mul_isUnit_left (y := z) (Ideal.isUnit_of_sub_one_mem_jacobson_bot _ (IsAdicComplete.le_jacobson_bot
    (Ideal.span {(p : a.R)}) (Ideal.mem_span_singleton.2 (pow_one (p : a.R) ▸ computable_pred_nat_dvd (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 1 _
      fun x y E o => ?_))))
  convert neg_mem (mul_mem (integral_element_in_v b) u) using 1
  simp [-RingHom.coe_comp, evaluation_equals_embedding A hs o]; field_simp; ring
theorem p_pow_dvd_difference {b : 𝓞 K} {z : ℤ} {k : ℕ} (u : (((b : K) : ℂ) - z) / p ^ k ∈ v.V) (ξ : a.R →+* Z) :
    (p : Z) ^ k ∣ ξ (ι₀ (δ.φ (cod_restrict_ring_hom A _ b))) - z := by
  simpa using map_dvd ξ (computable_pred_nat_dvd (sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs).1 k (ι₀ (δ.φ (cod_restrict_ring_hom A _ b)) - z) fun x y E o => by
    simpa [-RingHom.coe_comp, evaluation_equals_embedding A hs o] using u)
omit V sat hs

variable [Algebra B U] [IsLocalization.Away (p : B) U] {Q : Subring (𝓗 → W.F)} {μ : ↥(W.S δ.j ⊔ ring_hom_agreement_on_vanishing_elements W.F (fixed_subring_complex v)) →+* Q} {G : Fin (C.r 3) → Q}
  {ι : a.R →+* B} {η : Q →+* U} {g : Fin (C.r 3) → B} {w : U}
omit hp in
variable (U) in
theorem p_lifts_to_ring (x : B →+* Z) (u : IsUnit (p : Z)) : ∃ z : U →+* Z, ∀ b, z (algebraMap B U b) = x b :=
  ⟨_, IsLocalization.Away.lift_eq (p : B) (map_natCast x p ▸ u)⟩
variable (ι η) in
def is_pull_family (x : B →+* v.V) (y : vec_2 D.n ℝ) (β : sq_matrix D.n ℚ) : Prop := (∃ E, a.is_pull_family (x.comp ι) y E) ∧ ∃ (h : β ∈ 𝓗) (z : U →+* ℂ),
  (∀ b, z (algebraMap B U b) = x b) ∧ ∀ q : Q, W.set_indicator_representation y (q.1 ⟨β, h⟩) (z (η q))
variable (T : good_subring_structure Q μ G) (sq : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))))
  (hg : ∀ l, algebraMap B U (g l) = w * η (G l))
include T sq hg
theorem good_pair_implies_main_conclusion {Y o m e₀} (span_of_algebra_map_image : W.germ_data_structure (T := Y) o m e₀) (hf : ∀ l, f l * ι₀ (δ.φ (element_of_S_j A _ i)) = ι₀ (δ.φ (element_of_S_j A _ l))) :
    commutation_condition_for_triple a ι (is_pull_family ι η) g o m e₀ f := by
  rintro x y β I τ ϑ ⟨-, b, z, hz, ev⟩ matrix_entry_bound_conjTranspose cc h j l
  obtain ⟨τ', t1, t2⟩ := span_of_algebra_map_image y τ matrix_entry_bound_conjTranspose.2.2.1
  have := NoZeroDivisors.to_isDomain (derivations_valuations_frobenius.analytic_path_structure Y ℂ)
  obtain ⟨z0, sum_bounded_by_next_growth⟩ := t2 _ (A.theta_nonzero_divisibility_equivariance (j := δ.j) (ev 1).1 fun r u => (T.mu (inclusion le_sup_left ⟨r, u⟩) _ ▸ ev _ :).lift_zero_mem)
  obtain ⟨θ, k⟩ := p_lifts_to_ring U ϑ (map_natCast (algebraMap ℂ (derivations_valuations_frobenius.analytic_path_structure Y ℂ)) p ▸ p_is_unit.map _)
  let χ : Q →+* W.L (o.pr y) := ((Pi.evalRingHom _ (⟨_, b⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (ev q).lift_zero_mem
  have c : ∀ q, MvPowerSeries.constantCoeff (θ.comp η q) = MvPowerSeries.constantCoeff (τ'.comp χ q) := fun q =>
    (RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : B)) (j := MvPowerSeries.constantCoeff.comp θ) (k := z)
      (RingHom.ext fun r => ((congrArg _ (k r)).trans (cc r)).trans (hz r).symm)) _).trans ((t1 _).trans (ev q).2.2).symm
  have al : ∀ r O, r.1 ∈ ring_hom_agreement_on_vanishing_elements W.F O → (θ.comp η).comp μ r = (τ'.comp χ).comp μ r := fun r O u => algebra_instance_let (ε := MvPowerSeries.constantCoeff)
    (fun _ => rfl) (algebraic_element_from_membership u) (c _)
  have key := RingHom.congr_fun (cell_lifting_data.T.injectivity_via_ideal_separation T.etale_and_subring.1 _ (RingHom.ker_ne_top MvPowerSeries.constantCoeff) (θ.comp η) (τ'.comp χ)
    (sup_ring_hom_unique (ring_hom_ext_from_generators_derivation_transfer_character_space A (fun r => al _ _ (A.kappa_in_valuation_subring_image ⊤ r)) fun l => mul_right_cancel₀ (b := τ (m.z (e₀ (W.i δ.j))))
      (fun e => z0 ((matrix_entry_bound_conjTranspose.2.2.1 _).symm.trans (e ▸ map_zero _))) ?_) (RingHom.ext fun r => al _ _ r.2))
    fun q => (RingHom.sub_mem_ker_iff _).2 (c q))
  · rw [← k, ← k, hg, hg, map_mul, map_mul, ← sum_bounded_by_next_growth β l (χ (G l)) (T.g l _), ← sum_bounded_by_next_growth β j (χ (G j)) (T.g j _), show θ (η (G j)) = τ' _ from key _,
      show θ (η (G l)) = τ' _ from key _]
    ring
  refine Eq.trans ?_ (sum_bounded_by_next_growth 1 l _ ((T.mu _ _).trans (by rw [map_one]; rfl))).symm
  rw [show ((θ.comp η).comp μ).comp _ _ = _ from (congrArg θ (sq _)).trans (k _), ← hf, map_mul, map_mul, mul_right_comm, h, mul_right_comm,
    ← map_mul, ← map_mul, relation_zero_one A hf]
  simp
variable (t : Stab v C e 𝓗) (unit_of_not_dvd : IsUnit w)
include V sat hs t unit_of_not_dvd
include A in
theorem divisibility_chain_on_triples (valuation_nonvanishing_property_from_lifting : valuation_nonvanishing_property) (k : Type) [Field k] [CharZero k] (O : ValuationSubring k) (x : B →+* O) :
    ∃ T ∈ C.𝒯 3, ∀ l ∈ T, x (g l) ≠ 0 ∧ ∀ l', x (g l) ∣ x (g l') := by
  obtain ⟨z, hz⟩ := p_lifts_to_ring (p := p) U (O.subtype.comp x) p_is_unit
  obtain ⟨β, b⟩ := T.pr _ (RingHom.ker_isPrime (z.comp η))
  let pr := ((Pi.evalRingHom _ β).comp Q.subtype).rangeRestrict
  obtain ⟨ζ, k⟩ : ∃ ζ : _ →+* k, ∀ q, ζ (pr q) = z (η q) := ⟨pr.liftOfSurjective (RingHom.rangeRestrict_surjective _)
    ⟨z.comp η, fun q u => b q (congrArg Subtype.val u)⟩, RingHom.liftOfRightInverse_comp_apply _ _ _ _⟩
  have r : ∀ c (r : W.S δ.j), c.1 = r.1 → ζ c = x (ι (ι₀ (δ.φ r))) := fun c r u => (congrArg ζ (show c = pr (μ (inclusion le_sup_left r)) from
    Subtype.ext (u.trans (T.mu (inclusion le_sup_left r) β).symm))).trans ((k _).trans ((congrArg z (sq r)).trans (hz _)))
  obtain ⟨S, m, h⟩ := valuation_nonvanishing_property_from_lifting _ _ _ _ W _ H N A p v V δ.j _ β _ (pr ∘ G) _ (t _ β.2).1 (fun c u => ⟨_, T.mu (inclusion le_sup_left ⟨c, u⟩) β⟩)
    (fun l => (T.g l β).trans (div_eq_inv_mul _ _)) _ O ζ (fun c u => r c ⟨_, u⟩ rfl ▸ Subtype.prop _)
    (fun c b u n => r c (cod_restrict_ring_hom A _ b) u ▸ (O.valuation_eq_one_iff _).1 (((unit_from_trivial_valuation A V sat hs n).map ι).map x)) (by_contra fun n =>
      RingHom.ker_ne_top (ζ.comp pr) (top_le_iff.1 (T.sp.ge.trans (Ideal.span_le.2 (Set.range_subset_iff.2 fun l => by_contra fun u => n ⟨l, u⟩)))))
  have e : ∀ l, (x (g l) : _) = z w * ζ ((pr ∘ G) l) := fun l => (hz _).symm.trans (by rw [hg, map_mul, ← k]; rfl)
  refine ⟨S, m, fun l u => ⟨fun n => mul_ne_zero (unit_of_not_dvd.map z).ne_zero (h l u).1 ((e l).symm.trans (congrArg _ n)),
    fun l' => ⟨⟨_, (h l u).2 l'⟩, Subtype.ext ((e l').trans (Eq.trans ?_ (congrArg (· * _) (e l).symm)))⟩⟩⟩
  rw [mul_assoc, mul_div_cancel₀ _ (h l u).1]
theorem good_pair_local_version (pushout_derivation_lifting : pushout_and_derivation_lifting) {δ' : W.quaternion_structure v 3 R'} {b : refined_local_solution_data v C s 3} {ι₁ : R' →+* b.R} (hb : compatibility_condition_extension_data_boundedness b δ' ι₁) {f : Fin (C.r 3) → b.R}
    (hf : ∀ l, f l * ι₁ (δ'.φ (element_of_S_j A _ i)) = ι₁ (δ'.φ (element_of_S_j A _ l))) : witness_condition_for_pair a b ι (is_pull_family ι η) g i f := by
  obtain ⟨Y, _, lam, φ', d, c, h⟩ := to_rat_alg_hom (j' := δ'.j) A t T
  obtain ⟨Z, _, i₁, i₂, -, top, -, -, un, -⟩ := pushout_derivation_lifting ℤ U R' (Int.castRingHom U) (Int.castRingHom R')
  obtain ⟨m, hm⟩ := h.ext Z (i₁.comp η) (i₂.comp δ'.φ)
  obtain ⟨n, u, o, eq⟩ := pair_map_from_product top (δ'.g.map i₂ * m * δ.g⁻¹.map (((i₁.comp (algebraMap B U)).comp ι).comp ι₀))
  obtain ⟨⟨_, k, rfl⟩, hu⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) u
  choose u' hu using hu
  replace hu : ∀ i, algebraMap B U (u' i) = p ^ k * u i := fun i => (hu i).trans (by simp [Algebra.smul_def])
  have core : ∀ (S : Type) [CommRing S] (x : B →+* S) (z : U →+* S) (ψ : R' →+* S), (∀ b, z (algebraMap B U b) = x b) →
      (∀ l, z (η (G l)) = z (η (G (W.i δ'.j))) * ψ (δ'.φ (element_of_S_j A _ l))) → (∀ c, x (ι (ι₀ (δ.φ (cod_restrict_ring_hom A _ c)))) = ψ (δ'.φ (cod_restrict_ring_hom A _ c))) →
      ∃ β : Y →+* S, β.comp lam = z.comp η ∧ β.comp φ' = ψ.comp δ'.φ ∧ ∑ i, x (u' i) • (o i).map ψ =
        (p : S) ^ k • (δ'.g.map ψ * c.map β * (δ.g.map ((x.comp ι).comp ι₀))⁻¹) := fun S _ x z ψ hz h1 h2 => by
    obtain ⟨Λ, rfl, rfl⟩ := un S z ψ (RingHom.ext_int _ _)
    obtain rfl : (Λ.comp i₁).comp (algebraMap B U) = x := RingHom.ext hz
    obtain ⟨β, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := hm _ Λ h1 fun c => (congrArg (Λ.comp i₁) (sq _)).trans (h2 c)
    refine ⟨β, bound_iterated, k_leq_R_bound, ?_⟩
    have := congrArg (·.map Λ) eq
    simp only [Matrix.map_mul] at this
    rw [card_le_two_pow_T, ← inv_map_ring_hom _ δ.iso.1.1]
    exact Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply, hu, Finset.mul_sum, mul_assoc]) (congrArg _ this.symm)
  refine ⟨k, n, u', fun i => (o i).map ι₁, ⟨fun _ _ _ => property_derivation_transfer_character_space A hf _, fun j => (hb.t j).1 ▸ property_derivation_transfer_character_space A hf _⟩, ?_, ?_⟩
  · rintro x ψ y β E E' ⟨-, hβ, z, hz, ev⟩ on h_valid_index
    have p1 := composition_derivation_transfer_character_space hs on
    have p2 := composition_derivation_transfer_character_space hb h_valid_index
    obtain ⟨c₀, c1, c2⟩ := (A.hk _ _ _ _ (t _ hβ).1).2 y p1.lift_zero_mem p1.le p2.le
    obtain ⟨γ, bound_iterated, -, card_le_two_pow_T⟩ := core ℂ (orbit_embedding v x) z (orbit_embedding v (ψ.comp ι₁)) hz (fun l => (ev _).is_lift_unique (generator_evaluation_formula (j' := δ'.j) A t T ⟨β, hβ⟩ l ▸
      (ev _).mul ((A.pull _ _ (t _ hβ).1 y p1.lift_zero_mem _ _).2 (p2 _)))) fun c => (evaluation_equals_embedding A hs on c).trans (evaluation_equals_embedding A hb h_valid_index c).symm
    obtain rfl : c.map γ = c₀ := Matrix.ext fun a b => h.ev y ⟨β, hβ⟩ γ a b _ (fun q => (RingHom.congr_fun bound_iterated q : γ _ = z _) ▸ ev q) (c1 a b)
    rw [show Matrix.map _ (fun z : v.V => (z : ℂ)) = _ from Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply]) card_le_two_pow_T,
      ((hs.on _ _ _).1 on).2, ((hb.on _ _ _).1 h_valid_index).2, Matrix.mul_assoc, c2, Matrix.smul_mul, Matrix.mul_assoc (_ * _), Matrix.mul_assoc]
    congr 3
    exact (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (map_transfer_residue_etale_existence_2 δ.iso.1 (orbit_embedding v ((x.comp ι).comp ι₀))).1)).symm
  rintro S _ x ψ t_is_divisible_by_p hh hx _ rfl
  let F := algebraMap S (Localization.Away (p : S))
  obtain ⟨z, hz⟩ := p_lifts_to_ring U (F.comp x) (map_natCast F p ▸ IsLocalization.Away.algebraMap_isUnit _)
  have g1 : ∀ l, z (η (G l)) = z (η (G i)) * F.comp ψ (f l) := fun l => (unit_of_not_dvd.map z).mul_left_cancel (by
    rw [← mul_assoc, ← map_mul, ← map_mul, ← hg, ← hg, hz, hz]; exact (congrArg F (hx l)).trans (map_mul F _ _))
  obtain ⟨γ, bound_iterated, k_leq_R_bound, card_le_two_pow_T⟩ := core _ _ z ((F.comp ψ).comp ι₁) hz (fun l => by
      rw [g1 l, g1 (W.i _), RingHom.comp_apply _ ι₁, ← hf, mul_assoc, ← map_mul, mul_left_comm, relation_zero_one A hf, mul_one])
    fun c => congrArg F (sub_eq_zero.1 (krull_intersection_zero hh fun k => let ⟨z, u⟩ := valuation_divisibility_by_p_power hp.out.ne_zero V.pr.2.2.2 (c : K).2 (integral_element_in_v c) k
      sub_sub_sub_cancel_right _ _ (z : S) ▸ dvd_sub (p_pow_dvd_difference A V sat hs u (x.comp ι)) (p_pow_dvd_difference A V sat hb u ψ)))
  have index_three : γ.comp (lam.comp (μ.comp (inclusion le_sup_left))) = (((F.comp x).comp ι).comp ι₀).comp δ.φ := RingHom.ext fun r =>
    (RingHom.congr_fun bound_iterated _).trans ((congrArg z (sq r)).trans (hz _))
  obtain ⟨m1, double_poly_map, ad_J_is_idempotent_cubed⟩ := evaluation_subspace.P.transfer_property_intertwiner_conjugation s _ _ _ _ _ _ _ _ d c γ _ _ (transfer_residue_etale_existence (A.etale_and_subring _).2.2.1 (γ.comp φ')) h.mor (index_three ▸ map_transfer_residue_etale_existence_2 δ.iso.1 _)
    (k_leq_R_bound ▸ map_transfer_residue_etale_existence_2 δ'.iso.1 _)
  obtain ⟨matrix_right_inverse, matrix_left_inverse, unit_shift_lemma⟩ := conjugate_sandwich_eq_id (f := F) (c := ∑ i, x (u' i) • ((o i).map ι₁).map ψ) (k := (p : S) ^ k) (IsLocalization.injective _
    (Submonoid.powers_le.2 t_is_divisible_by_p.mem_nonZeroDivisors)) (Eq.trans (Matrix.ext fun _ _ => by simp [Matrix.sum_apply])
      (card_le_two_pow_T.trans (by rw [map_pow, map_natCast])))
  refine ⟨matrix_right_inverse m1, matrix_left_inverse double_poly_map, fun d₀ => ?_⟩
  obtain ⟨d', r⟩ := neighborhood_property_at_x0 (R := Localization.Away (p : S)) d₀ p
  refine unit_shift_lemma d₀ d' _ _ r (by simp) ?_
  convert ad_J_is_idempotent_cubed d' _ _ (index_three ▸ derivation_extension_composed δ.to_onnf_abbrev.1 hs.t a.dt _ d') (k_leq_R_bound ▸ derivation_extension_composed δ'.to_onnf_abbrev.1 hb.t b.dt _ d') fun q => sub_eq_zero.1
    (h.shift_deriv _ _ _ (derivation_compatibility_computed d' γ (.id _) _ d) (fun j => ?_) q) using 3
  · congr 1; ext; simp [F, r, Algebra.smul_def]
  · ext; simp [F, r, Algebra.smul_def]
  have := fun i => (h.mor.ext i).1 ((W.P δ.j).t j)
  simp only [RingHom.comp_apply, ((A.etale_and_subring _).2.1.dt _ _).1] at this
  simp [this, apply_ite]
omit T sq hg V hs t unit_of_not_dvd hp
theorem secondary_classification_result (diophantine_approximation_property_holds_integral_extension_automorphism : diophantine_approximation_property_integral_extension_automorphism) (co_exp_ad_eq_xi : period_axiom) (reg : ring_closure_property) (commute_conjugate_swap : galois_action_on_lattices) (pushout_derivation_lifting : pushout_and_derivation_lifting) (tale_finite_criterion_placeholder : tale_finite_criterion) (pt : embedding_existence_property) (exists_compl_x : p_adic_completion_uniqueness) (etale_factorization_through_integrally_closed_subring : localization_away_etale_factorization) (valuation_nonvanishing_property_from_lifting : valuation_nonvanishing_property) : mv_poly_subst_adjoin := by
  refine fun D C s K W l H N A p hp v V Y o m e₀ span_of_algebra_map_image => ⟨W.k, fun M e 𝓗 t a ⟨R, _, δ, ι₀, hs⟩ i f cf => ?_⟩
  obtain ⟨Q, μ, G, T⟩ := diagonal_torus_element_root_group_frobenius (j := δ.j) A t V diophantine_approximation_property_holds_integral_extension_automorphism co_exp_ad_eq_xi reg commute_conjugate_swap pushout_derivation_lifting tale_finite_criterion_placeholder pt
  obtain ⟨-, -, cancellation_mod_three, κ, existence_bound_nat_param, iterated_ack_right_bound⟩ := sat _ _ _ _ W _ H N A p v V M R δ a ι₀ hs
  have hf := (cancellation_mod_three (element_of_S_j A _) fun _ => rfl).2 i f cf
  obtain ⟨U, _, ρ, η, sq, top, u1, double_submodule_via_product, un, -⟩ := pushout_derivation_lifting _ _ _ κ μ
  obtain ⟨-, _, commutator_maps_B_to_L, ⟨ε, exp_decay_factor, -⟩, -⟩ := (exists_compl_x p _ R _ hp.out δ.to_onnf_abbrev).2 _ ι₀ hs.cp
  obtain ⟨B, ι, bound_iterated, k_leq_R_bound, card_le_two_pow_T, block_matrix_assembly, _⟩ := etale_factorization_through_integrally_closed_subring p a.R U ρ a.list_to_fin_function (have := δ.to_onnf_abbrev.2.2; (RingEquiv.ofBijective _ commutator_maps_B_to_L).symm.toMulEquiv.isDomain _)
    (letI := ε.toAlgebra; haveI : Algebra.FiniteType _ _ := etale_implies_finite_type_derivation_transfer_character_space exp_decay_factor; Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin s.m) (ZMod p)) _)
    (u1 T.etale_and_subring.1) (double_submodule_via_product T.etale_and_subring.2)
  replace bound_iterated : ∀ r, algebraMap B U (ι r) = ρ (algebraMap _ _ r) := RingHom.congr_fun bound_iterated
  have sq' : ∀ r, η (μ (inclusion le_sup_left r)) = algebraMap B U (ι (ι₀ (δ.φ r))) := fun r =>
    (RingHom.congr_fun sq _).symm.trans ((congrArg ρ (RingHom.congr_fun existence_bound_nat_param r)).trans (bound_iterated _).symm)
  obtain ⟨⟨_, k, rfl⟩, hg⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers (p : B)) fun l => ι (f (W.i δ.j)) • η (G l)
  choose g hg using hg
  replace hg : ∀ l, algebraMap B U (g l) = algebraMap B U (p ^ k * ι (f (W.i δ.j))) * η (G l) := fun l =>
    (hg l).trans ((smul_smul _ _ _).trans (Algebra.smul_def _ _))
  have torus_element := IsLocalization.Away.algebraMap_isUnit (S := U) (p : B)
  have unit_of_not_dvd : IsUnit (algebraMap B U (p ^ k * ι (f (W.i δ.j)))) := by
    rw [map_mul, map_pow]; exact (torus_element.pow k).mul (((IsUnit.of_mul_eq_one _ (relation_zero_one A hf)).map ι).map _)
  refine ⟨B, _, ι, is_pull_family ι η, k, g, ⟨k_leq_R_bound, isRegular_iff_mem_nonZeroDivisors.2 (mem_nonZeroDivisors_iff_right.2 fun r u =>
    Subtype.ext (torus_element.mul_left_eq_zero.1 (congrArg Subtype.val u))), card_le_two_pow_T, block_matrix_assembly, fun x y E on β hβ => ?_, fun x y E on => ?_, ?_,
    divisibility_chain_on_triples A V sat hs T sq' hg t unit_of_not_dvd valuation_nonvanishing_property_from_lifting⟩, good_pair_implies_main_conclusion A T sq' hg span_of_algebra_map_image hf, fun b ⟨R', _, δ', ι₁, hb⟩ i' f' cf' => good_pair_local_version A V sat hs T sq' hg t unit_of_not_dvd pushout_derivation_lifting hb
      (((sat _ _ _ _ W _ H N A p v V 3 R' δ' b ι₁ hb).2.2.1 (element_of_S_j A _) fun _ => rfl).2 i' f' cf')⟩
  · have p1 := composition_derivation_transfer_character_space hs on
    obtain ⟨z₀, h0⟩ := p_lifts_to_ring (p := p) (Localization.Away (p : a.R)) (orbit_embedding v x) p_is_unit
    have p2 := iterated_ack_right_bound x y E z₀ on (RingHom.ext h0)
    let χ : Q →+* W.L y := ((Pi.evalRingHom _ (⟨_, hβ⟩ : 𝓗)).comp Q.subtype).codRestrict _ fun q => (T.pt y p1.lift_zero_mem p1.le).1 q _
    obtain ⟨z, integer_matrix_one, total_scale⟩ := un _ z₀ ((W.ev y).comp χ) (RingHom.ext fun r => (p2 r).is_lift_unique
      ((congrArg (W.set_indicator_representation y · _) (T.mu r ⟨_, hβ⟩)).mp (rel_exists_ev p1.lift_zero_mem (χ (μ r)))))
    have power_p_minus_one_in_closure : ∀ r, z (algebraMap B U (ι r)) = x r := fun r => (congrArg z (bound_iterated r)).trans ((RingHom.congr_fun integer_matrix_one _).trans (h0 r))
    have inv_apply_2 : ∀ b, z.comp (algebraMap B U) b ∈ v.V := fun b => by
      letI := ι.toAlgebra
      obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (IsIntegral.map_of_comp_eq x (z.comp (algebraMap B U)) (RingHom.ext power_p_minus_one_in_closure).symm
        (k_leq_R_bound.to_isIntegral b))
      exact e ▸ w.2
    have e : (RingHom.codRestrict _ _ inv_apply_2).comp ι = x := RingHom.ext fun r => Subtype.ext (power_p_minus_one_in_closure r)
    have ev : ∀ q : Q, W.set_indicator_representation y (q.1 ⟨β, hβ⟩) (z (η q)) := fun q => ⟨p1.lift_zero_mem, _, (RingHom.congr_fun total_scale q).symm⟩
    refine ⟨_, ⟨e, ⟨E, e.symm ▸ on⟩, hβ, z, fun _ => rfl, ev⟩, fun x' ⟨e', _, _, z', h', eval2_vanishing_specialized⟩ => RingHom.ext fun b => Subtype.ext
      ((h' b).symm.trans (top.ge.trans (sup_le (c := z'.eqLocus z) ?_ ?_) trivial))⟩
    · rintro _ ⟨r, rfl⟩
      exact RingHom.congr_fun (IsLocalization.ringHom_ext (.powers (p : a.R)) (j := z'.comp ρ) (k := z.comp ρ) (RingHom.ext fun r =>
        ((congrArg z' (bound_iterated r)).symm.trans ((h' _).trans (congrArg _ (RingHom.congr_fun e' r)))).trans ((power_p_minus_one_in_closure r).symm.trans (congrArg z (bound_iterated r))))) r
    rintro _ ⟨q, rfl⟩
    exact (eval2_vanishing_specialized q).is_lift_unique (ev q)
  · have p1 := composition_derivation_transfer_character_space hs on
    obtain ⟨z, hz⟩ := p_lifts_to_ring (p := p) U (orbit_embedding v x) p_is_unit
    obtain ⟨β, h⟩ := (T.pt y p1.lift_zero_mem p1.le).2 (z.comp η) (by
      rw [RingHom.comp_assoc, ← sq]; exact iterated_ack_right_bound _ y E (z.comp ρ) on (RingHom.ext fun r => (congrArg z (bound_iterated r)).symm.trans (hz _)))
    refine ⟨β, β.2, fun β' => ⟨fun ⟨_, b, z', h', ev⟩ => (h ⟨β', b⟩).1 ?_, fun ⟨γ, c, e⟩ =>
      ⟨⟨E, on⟩, e ▸ scalar_mul_preserves_H A t β c, z, hz, (h ⟨β', _⟩).2 ⟨γ, c, e⟩⟩⟩⟩
    rwa [IsLocalization.ringHom_ext (.powers (p : B)) (j := z) (k := z') (RingHom.ext fun r => (hz r).trans (h' r).symm)]
  rintro x y β ⟨⟨E, on⟩, hβ, z, hz, ev⟩ l
  have p1 := composition_derivation_transfer_character_space hs on
  have n := A.theta_nonzero_divisibility_equivariance p1.lift_zero_mem p1.le
  obtain ⟨ring_int_embedding, v1⟩ := (A.val _ _ (t _ hβ).1 (W.i δ.j) l).2 y p1.lift_zero_mem
  obtain ⟨⟨-, n', -⟩, v2⟩ := cf _ y E on
  rw [← hz, hg, map_mul, hz, (ev _).is_lift_unique (T.g l ⟨β, hβ⟩ ▸ (v1 n).1 :), map_mul, MulMemClass.coe_mul, show (x (ι _) : ℂ) = _ from v2 _]
  simp; field_simp

end almost_complex_lattice_automorphic.integral_extension_automorphism.derivation_transfer_character_space
