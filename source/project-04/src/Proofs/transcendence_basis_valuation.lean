import Proofs.valuation_intermediate_field
import Proofs.transcendence_basis_transfer_2
import Proofs.valuation_transcendence_adjoin
set_option autoImplicit false
noncomputable section
namespace transcendence_main_conjectures.dvr_valuation_independence.S
open MvPolynomial Set IntermediateField GT derivation_approximation_framework
open reduction_valuation_roth (value_group_of_family)
variable {k F L K σ ρ : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K] [IsScalarTower k F L] {j : K →ₐ[k] L} {O : ValuationSubring L}
omit [Algebra k F] [IsScalarTower k F L] in
theorem algebraic_independence_preservation_algebraic_independence_and_transcendence (G : ∀ (ι : Type) [Fintype ι] (a : ι → F) (f : ι → K), LinearIndependent k f → O.valuation (∑ l, a l • j (f l)) = value_group_of_family O (algebraMap F L ∘ a)) (m : ∀ a, j a ∈ O)
    {x : σ → K} (independent_2 : AlgebraicIndependent k x) {y : σ → L} (h : ∀ s, O.valuation (y s - j (x s)) < 1) : AlgebraicIndependent F y := algebraicIndependent_iff.2 fun P e => by_contra fun n => by
  have g := G P.support (fun α => P.coeff α) _ (((basisMonomials σ k).linearIndependent.map' (aeval x).toLinearMap (LinearMap.ker_eq_bot.2 independent_2)).comp Subtype.val Subtype.val_injective)
  obtain ⟨α, hα⟩ := support_nonempty.2 n
  have p : 0 < value_group_of_family O (algebraMap F L ∘ fun α : P.support => P.coeff α) :=
    (zero_lt_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 (mem_support_iff.1 hα)))).trans_le (valuation_le_sup_weight O (algebraMap F L ∘ fun α : P.support => P.coeff α) ⟨α, hα⟩)
  have e' : ∑ α : P.support, P.coeff α • aeval y (monomial α.1 (1 : k)) = 0 := by
    rw [Finset.sum_coe_sort P.support fun α => P.coeff α • aeval y (monomial α (1 : k)), ← e]
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, map_one, one_mul, Algebra.smul_def]
  rw [← Valuation.map_neg, ← zero_sub, ← e', ← Finset.sum_sub_distrib] at g
  refine (O.valuation.map_sum_lt p.ne' fun α _ => ?_).ne g
  rw [← smul_sub, Algebra.smul_def, map_mul]
  refine (mul_le_mul' (valuation_le_sup_weight O (algebraMap F L ∘ fun α : P.support => P.coeff α) α) le_rfl).trans_lt (mul_lt_of_lt_one_right p ?_)
  have := valuation_transcendence_adjoin_properties.of_target (fun c => j.commutes c ▸ m _) (y := fun s => j (x s)) (fun s => m _) h (monomial α.1 1)
  rwa [← comp_aeval_apply] at this
theorem mk_word [Fintype ρ] (u : ∀ a ≠ 0, O.valuation (j a) = 1) (m : ∀ a, j a ∈ O) (β : ρ → K) {a b : ρ → k} {a' b' : ρ → F} (ha : ∀ l, O.valuation (algebraMap F L (a' l - algebraMap k F (a l))) < 1)
    (hb : ∀ l, O.valuation (algebraMap F L (b' l - algebraMap k F (b l))) < 1) (n : ∑ l, b l • β l ≠ 0) :
    O.valuation ((∑ l, a' l • j (β l)) / (∑ l, b' l • j (β l)) - j ((∑ l, a l • β l) / ∑ l, b l • β l)) < 1 := by
  have s : ∀ {c : ρ → k} {c' : ρ → F}, (∀ l, O.valuation (algebraMap F L (c' l - algebraMap k F (c l))) < 1) → O.valuation (∑ l, c' l • j (β l) - j (∑ l, c l • β l)) < 1 := fun {c _} h => by
    rw [map_sum, ← Finset.sum_sub_distrib]
    refine O.valuation.map_sum_lt one_ne_zero fun l _ => ?_
    rw [map_smul, ← algebraMap_smul F (c l), ← sub_smul, Algebra.smul_def]
    exact valuation_transcendence_adjoin_properties.small (h l) (m _)
  have d := (O.valuation.map_eq_of_sub_lt ((s hb).trans_eq (u _ n).symm)).trans (u _ n)
  have d0 : ∑ l, b' l • j (β l) ≠ 0 := fun e => by simp [e] at d
  have := O.valuation.map_sub_lt (s ha) (valuation_transcendence_adjoin_properties.small (s hb) (m ((∑ l, a l • β l) / ∑ l, b l • β l)))
  rwa [sub_mul, ← map_mul j, mul_div_cancel₀ _ n, sub_sub_sub_cancel_right, ← mul_div_cancel₀ (∑ l, a' l • j (β l)) d0, ← mul_sub, map_mul, d, one_mul] at this
theorem extend_to_transcendence_basis (fg : field_extension_finitely_generated k K) {x : σ → K} (independent_2 : AlgebraicIndependent k x) : ∃ (κ : Type) (_ : Fintype κ) (z : κ → K), IsTranscendenceBasis k (Sum.elim x z) := by
  obtain ⟨s, hs⟩ := valuation_transcendence_adjoin_properties.fg_top_descends (Ω := adjoin k (range x)) fg
  obtain ⟨Y, hY⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition (k := adjoin k (range x)) (Subtype.val : s → K) (by rw [Subtype.range_coe_subtype]; exact hs)
  let x' : σ → adjoin k (range x) := fun i => ⟨x i, subset_adjoin k _ ⟨i, rfl⟩⟩
  have g : adjoin k (range x') = ⊤ := valuation_transcendence_adjoin_properties.gen x
  have a : AlgebraicIndependent k x' := .of_comp (adjoin k (range x)).val independent_2
  have b := a.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun a => isAlgebraic_adjoin_iff.1 (isAlgebraic_algebraMap (⟨a, g.ge mem_top⟩ : adjoin k (range x')))⟩
  have t := valuation_transcendence_adjoin_properties.basis_2 b hY
  rw [show algebraMap (adjoin k (range x)) K ∘ x' = x from _root_.funext fun _ => rfl] at t
  exact ⟨Y, Fintype.ofFinite Y, _, t⟩
theorem valuation_aeval_preservation_algebraic_independence_and_transcendence (hk : ∀ c, algebraMap k L c ∈ O) {x : ρ → L} {i : σ} {y : σ → L} {i' : ρ} (d : ∀ P : MvPolynomial ρ k, P ≠ 0 → i' ∉ P.vars → O.valuation (aeval x P) = 1) (f : σ → ρ)
    (inj : f.Injective) (m : ∀ s, x (f s) ∈ O) (h : ∀ s, O.valuation (y s - x (f s)) < 1) {P : MvPolynomial σ k} (n : P ≠ 0) (q : i ∉ P.vars) (e : f i = i' := by rfl) :
    O.valuation (aeval y P) = 1 := by
  have b := d (rename f P) ((map_ne_zero_iff _ (rename_injective _ inj)).2 n) fun y => by
    obtain ⟨s, y, e'⟩ := mem_vars_rename _ _ y
    exact q (inj (e'.trans e.symm) ▸ y)
  rw [aeval_rename] at b
  exact (O.valuation.map_eq_of_sub_lt ((valuation_transcendence_adjoin_properties.of_target hk (y := x ∘ f) m h P).trans_eq b.symm)).trans b
theorem transcendence_basis_from_option {v : Option σ → K} (top : adjoin k (range v) = ⊤) (a : AlgebraicIndependent k (v ∘ some)) (n : ¬ AlgebraicIndependent k v) : IsTranscendenceBasis k (v ∘ some) := by
  have e : (fun o : Option σ => o.elim (v none) (v ∘ some)) = v := _root_.funext fun o => by cases o <;> rfl
  have l : adjoin k (range v) ≤ (algebraicClosure (adjoin k (range (v ∘ some))) K).restrictScalars k := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
    cases o with
    | none => exact mem_algebraicClosure_iff.2 (isAlgebraic_adjoin_iff.2 (not_not.1 fun q => n (e ▸ AlgebraicIndependent.option_iff.2 ⟨a, q⟩)))
    | some s => exact mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨_, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin k (range (v ∘ some)))))
  exact a.isTranscendenceBasis_iff_isAlgebraic.2 (isAlgebraic_adjoin_iff_top.1 ⟨fun x => mem_algebraicClosure_iff.1 (l (top.ge mem_top))⟩)

theorem abs_approximability (monomial_weight : valuation_subring_existence_derivation_approximation_framework) (valuation_extension_property_instance : valuation_extension_property_derivation_approximation_framework) (reduction_map_adjoin_preserved : height_multiplicative_transcendence_main_conjectures) (sub : height_transfer_through_algebraic_map_derivation_approximation_framework) (linear_form_in_pi_rho : valuation_ring_extension_property_derivation_approximation_framework) [CharZero k] [IsAlgClosed k] (fg : field_extension_finitely_generated k K) (fr : independent_pair_structure F j) {π R : Type} [Finite π] [Fintype σ] [Field R] [Algebra F R]
    [Algebra R L] [Algebra k R] [IsScalarTower F R L] [IsScalarTower k R L] [IsScalarTower k F R] {p : π → k} {η : π → F} (top : adjoin k (range η) = ⊤)
    (h0 : ∀ P : MvPolynomial π k, aeval η P = 0 → aeval p P = 0) {w : Option σ → K} {v : Option σ → R} (scaled_R_element : adjoin F (range v) = ⊤)
    (c : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ l, O.valuation (algebraMap F L (η l - algebraMap k F (p l))) < 1) →
      ∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1)
    (independent_2 : AlgebraicIndependent k (w ∘ some)) (le_add_dup : ¬ AlgebraicIndependent F v) (gt : transcendence_basis_derivation_property k (adjoin k (range w))) : transcendence_basis_derivation_property F R := by
  classical
  have N : ∀ O : ValuationSubring L, (∀ a ≠ 0, O.valuation (j a) = 1) → (∀ a, j a ∈ O) → (∀ o, O.valuation (algebraMap R L (v o) - j (w o)) < 1) →
      ∀ P : MvPolynomial (Option σ) k, O.valuation (algebraMap R L (aeval v P)) < 1 ↔ aeval w P = 0 := fun O u m h P => by
    have := valuation_transcendence_adjoin_properties.of_target (fun c => j.commutes c ▸ m _) (x := algebraMap R L ∘ v) (y := fun s => j (w s)) (fun s => m _) h P
    rw [← comp_aeval_apply, aeval_algebraMap_apply] at this
    exact ⟨fun l => by_contra fun n => l.ne ((O.valuation.map_eq_of_sub_lt (this.trans_eq (u _ n).symm)).trans (u _ n)), fun e => by rwa [e, map_zero, sub_zero] at this⟩
  by_cases eq : ∀ i, η i = algebraMap k F (p i)
  · have t : ∀ a ≠ (0 : L), (⊤ : ValuationSubring L).valuation a = 1 := fun a n => valuation_transcendence_adjoin_properties.constant_color_count n trivial trivial
    have u := fun a (n : a ≠ 0) => t (j a) ((map_ne_zero j).2 n)
    obtain ⟨i, hi⟩ := valuation_transcendence_adjoin_properties.lift w v fun P => Iff.trans ⟨fun e => by simp [e], fun l => by_contra fun n => l.ne (t _ ((map_ne_zero _).2 n))⟩
      (N ⊤ u (fun _ => trivial) (c ⊤ u (fun _ => trivial) fun l => by simp [eq l]) P)
    exact sub k F R _ i gt (valuation_transcendence_adjoin_properties.fg_submodule_scaling scaled_R_element) ⟨fun a => isAlgebraic_algebraMap (⟨a, (scaled_R_element.ge.trans (adjoin.mono _ _ _ (range_subset_iff.2 hi))) mem_top⟩ : adjoin F (range i))⟩
  obtain ⟨Z, morphism_evaluation_at_points⟩ := valuation_transcendence_adjoin_properties.basis_repr_decomposition η top
  have := Fintype.ofFinite Z
  obtain ⟨A, a, spec_inclusion_localization, upper_half_digit, a0, ia, hA⟩ := valuation_transcendence_adjoin_properties.sequence_term η p h0 (not_forall.1 eq)
  obtain ⟨h_valuation_subring_5, t₀, i, d₁, lambda_slope, va⟩ := monomial_weight k F (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) Z _ A a morphism_evaluation_at_points spec_inclusion_localization upper_half_digit a0 ia
  obtain ⟨t, d₀, un⟩ : ∃ t, transcendence_basis_special_element k h_valuation_subring_5 t i ∧ uniform_random_variable h_valuation_subring_5 (t i) := by
    obtain ⟨-, -, ⟨ϖ, u⟩, up, -⟩ := valuation_extension_property_instance k F (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) Z h_valuation_subring_5 t₀ i d₁
    exact ⟨_, up ϖ u, by rwa [Function.update_self]⟩
  obtain ⟨κ, _, z, poly_size_bound⟩ := extend_to_transcendence_basis fg independent_2
  obtain ⟨O, e_maps_into_O, d, -, G⟩ := reduction_map_adjoin_preserved k F L K j fg (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) (fun _ a => (eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k K)).le (mem_algebraicClosure_iff.2 a)) fr Z _ h_valuation_subring_5 t i _ d₀ un poly_size_bound
  have u : ∀ a ≠ 0, O.valuation (j a) = 1 := fun a n => by
    simpa [value_group_of_family] using G Unit (fun _ => 1) (fun _ => a) (linearIndependent_unique_iff.2 n)
  have m : ∀ a, j a ∈ O := fun a => (eq_or_ne a 0).elim (fun e => by rw [e, map_zero]; exact O.zero_mem) fun n => (O.valuation_le_one_iff _).1 (u a n).le
  have cl := c O u m fun l => (valuation_transcendence_adjoin_properties.box_eqv _ O).lt_one_iff_lt_one.1 (e_maps_into_O ▸ hA _ lambda_slope va l)
  have a1 : AlgebraicIndependent F (v ∘ some) := .of_comp (IsScalarTower.toAlgHom F R L) (algebraic_independence_preservation_algebraic_independence_and_transcendence G m independent_2 (y := fun s => algebraMap R L (v (some s))) fun s => cl (some s) :)
  have a2 := transcendence_basis_from_option scaled_R_element a1 le_add_dup
  have h_flat_case_cond : ∀ s, algebraMap F L (t s) ∈ O := fun s => e_maps_into_O.ge ((valuation_extension_property_instance k F (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) Z _ t i d₀).2.1 s)
  have d' : transcendence_basis_special_element k (O.comap (algebraMap R L)) (Sum.elim (algebraMap F R ∘ t) (v ∘ some)) (.inl i) := by
    refine ⟨valuation_transcendence_adjoin_properties.basis_2 d₀.1 a2, (valuation_transcendence_adjoin_properties.box_eqv (algebraMap R L) O).lt_one_iff_lt_one.2 ?_, fun P n q => (valuation_transcendence_adjoin_properties.box_eqv (algebraMap R L) O).eq_one_iff_eq_one.2 ?_⟩
    · rw [Valuation.comap_apply, Sum.elim_inl, Function.comp_apply, ← IsScalarTower.algebraMap_apply]
      exact d.2.1
    rw [Valuation.comap_apply, ← aeval_algebraMap_apply]
    refine valuation_aeval_preservation_algebraic_independence_and_transcendence (fun c => j.commutes c ▸ m _) d.2.2 (Sum.map id .inl) (Function.injective_id.sumMap Sum.inl_injective) ?_ ?_ n q
    · rintro (s | s)
      exacts [h_flat_case_cond s, m _]
    · rintro (s | s)
      · simp [← IsScalarTower.algebraMap_apply]
      · exact cl (some s)
  have hO : ∀ o, v o ∈ O.comap (algebraMap R L) := fun o => by
    simpa using O.add_mem _ _ ((O.valuation_le_one_iff _).1 (cl o).le) (m (w o))
  have cubic_polynomial_derivation_existence_localization : field_extension_finitely_generated k R := valuation_transcendence_adjoin_properties.fg_transitivity_top (valuation_transcendence_adjoin_properties.fg_submodule_scaling top) (valuation_transcendence_adjoin_properties.fg_submodule_scaling scaled_R_element)
  obtain ⟨height_data_distance, valuation_subring_from_family, -, -, -, reduction_mod_W⟩ := valuation_extension_property_instance k R cubic_polynomial_derivation_existence_localization (Z ⊕ σ) _ _ _ d'
  obtain ⟨S, _, _, φ, value_group_s, lo, hc, ev⟩ := valuation_transcendence_adjoin_properties.project_2 (σ := Option σ) height_data_distance.2
  obtain ⟨element_of_S_j, tsum_power_series⟩ := reduction_mod_W S φ (fun o => φ ⟨_, valuation_subring_from_family o.1⟩) value_group_s lo hc fun o => ⟨_, rfl⟩
  obtain ⟨g, hg⟩ := valuation_transcendence_adjoin_properties.lift w (fun o => φ ⟨v o, hO o⟩) fun P => (ev v hO P).trans ((valuation_transcendence_adjoin_properties.box_eqv _ O).lt_one_iff_lt_one.trans (N O u m cl P))
  refine linear_form_in_pi_rho k F R S Z σ t _ i _ φ (fun o => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩) cubic_polynomial_derivation_existence_localization d₀.1 d' value_group_s lo hc (fun o => ⟨_, rfl⟩) (sub k _ S _ g gt (valuation_transcendence_adjoin_properties.fg_top_descends element_of_S_j) (valuation_transcendence_adjoin_properties.algebraic_identity_TEPQ tsum_power_series _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, valuation_subring_from_family (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩) := subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, valuation_subring_from_family (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hg (some o))
end transcendence_main_conjectures.dvr_valuation_independence.S
