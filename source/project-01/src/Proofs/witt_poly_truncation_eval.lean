import Proofs.witt_vector_filtration_6

noncomputable section
namespace bounded_height_framework_2.witt_vector_valuation_filtration
open entropy_decomposition_determinant entropy_decomposition_determinant.module_map_teichmuller.graded_ideal_witt_constructions MvPolynomial bounded_height_framework_2.height_bound_implications.ratio_in_submodule

namespace witt_polynomial_evaluation

variable {p : ℕ} {K : Type} [Field K]

theorem eval_comp_ring_hom [Fact p.Prime] {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S'] (dep : ι → ℕ) (f : S →ₐ[K] S') (z : valuation_ring_structure p ι S) (Q : computable_with_exp_bound K dep) :
    ev K dep (valuation_ring_structure.map f.toRingHom z) Q = f (ev K dep z Q) := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [valuation_ring_structure.map, WittVector.map_coeff]

theorem eval_congr_on_vars {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : valuation_ring_structure p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  unfold ev
  congr 1
  funext v
  exact h _ _ v.2

theorem witt_poly_truncation_well_defined [Fact p.Prime] {α S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z z' : valuation_ring_structure p α S) (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l))
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.truncate n (witt_eval_hom_witt_vector_polynomial_idioms p K z P) = WittVector.truncate n (witt_eval_hom_witt_vector_polynomial_idioms p K z' P) := by
  unfold witt_eval_hom_witt_vector_polynomial_idioms
  rw [← RingHom.comp_apply, comp_eval₂Hom, ← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  funext l
  exact h l

theorem witt_poly_map_commute [Fact p.Prime] {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S']
    [Algebra K S']
    (f : S →ₐ[K] S') (z : valuation_ring_structure p α S) (P : MvPolynomial α (WittVector p K)) :
    WittVector.map f.toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p K z P) = witt_eval_hom_witt_vector_polynomial_idioms p K (valuation_ring_structure.map f.toRingHom z) P := by
  unfold witt_eval_hom_witt_vector_polynomial_idioms
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  have hf : (WittVector.map (p := p) f.toRingHom).comp (WittVector.map (algebraMap K S)) =
      WittVector.map (algebraMap K S') :=
    RingHom.ext fun w => WittVector.ext fun j => by simp [WittVector.map_coeff]
  rw [hf]
  rfl

theorem ev_X_eq {ι S : Type} [CommRing S] [Algebra K S] (dep : ι → ℕ) (z : valuation_ring_structure p ι S) (v : tree_node_tree_pullback_submodule dep) :
    ev K dep z (X v) = (z v.1.1).coeff v.1.2 :=
  aeval_X _ _

theorem truncate_n_map_ghostComp_eq [Fact p.Prime] {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ)
    (z : valuation_ring_structure p ι S) (l : ι) :
    WittVector.truncate n
        (valuation_ring_structure.map (ev K (fun _ : ι => n) z).toRingHom (teichm_ller_lift p (fun _ : ι => n) K) l) =
      WittVector.truncate n (z l) := by
  ext j
  simp only [WittVector.coeff_truncate, valuation_ring_structure.map, WittVector.map_coeff, teichm_ller_lift, WittVector.coeff_mk, j.2,
    dite_true]
  exact ev_X_eq _ z _

section Universal
variable (p K) [Fact p.Prime] (n : ℕ) {α β : Type}
  (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K))

def denominator_coeff_zero : local_chart_data_theta_series_lie_algebra K n α := (witt_eval_hom_witt_vector_polynomial_idioms p K (teichm_ller_lift p (fun _ : α => n) K) den).coeff 0

abbrev away_ring_witt_polynomial_evaluation : Type := Localization.Away (denominator_coeff_zero p K n den)

def numerator_witt_in_away : valuation_ring_structure p α (away_ring_witt_polynomial_evaluation p K n den) :=
  valuation_ring_structure.map (IsScalarTower.toAlgHom K (local_chart_data_theta_series_lie_algebra K n α) (away_ring_witt_polynomial_evaluation p K n den)).toRingHom
    (teichm_ller_lift p (fun _ : α => n) K)

theorem coeff_zero_algebraMap_eq :
    (witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) den).coeff 0 =
      algebraMap _ (away_ring_witt_polynomial_evaluation p K n den) (denominator_coeff_zero p K n den) := by
  rw [numerator_witt_in_away, ← witt_poly_map_commute, WittVector.map_coeff]
  rfl

def unit_in_away_ring [CharP (away_ring_witt_polynomial_evaluation p K n den) p] : (WittVector p (away_ring_witt_polynomial_evaluation p K n den))ˣ :=
  WittVector.mkUnit (a := (IsLocalization.Away.algebraMap_isUnit (denominator_coeff_zero p K n den)).unit)
    (A := witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) den) (by
      rw [coeff_zero_algebraMap_eq, IsUnit.unit_spec])

def num_witt_extended [CharP (away_ring_witt_polynomial_evaluation p K n den) p] : valuation_ring_structure p (α ⊕ β) (away_ring_witt_polynomial_evaluation p K n den) :=
  Sum.elim (numerator_witt_in_away p K n den) fun l =>
    ↑(unit_in_away_ring p K n den)⁻¹ * witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) (num l)

theorem ev_coeff_zero (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : valuation_ring_structure p α S) :
    ev K (fun _ : α => n) x (denominator_coeff_zero p K n den) = (witt_eval_hom_witt_vector_polynomial_idioms p K x den).coeff 0 := by
  have h := congrArg (fun w => TruncatedWittVector.coeff ⟨0, hn⟩ w)
    (witt_poly_truncation_well_defined n _ x (truncate_n_map_ghostComp_eq (K := K) n x) den)
  simp only [WittVector.coeff_truncate] at h
  rw [← h, ← witt_poly_map_commute, WittVector.map_coeff]
  rfl

def lift_to_away_ring (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : valuation_ring_structure p α S)
    (h : IsUnit ((witt_eval_hom_witt_vector_polynomial_idioms p K x den).coeff 0)) : away_ring_witt_polynomial_evaluation p K n den →ₐ[K] S :=
  IsLocalization.liftAlgHom (M := Submonoid.powers (denominator_coeff_zero p K n den))
    (f := ev K (fun _ : α => n) x) (by
    rintro ⟨_, k, rfl⟩
    rw [map_pow, ev_coeff_zero p K n den hn]
    exact h.pow k)

theorem lift_agrees_on_algebraMap (hn : 0 < n) {S : Type} [CommRing S] [Algebra K S] (x : valuation_ring_structure p α S)
    (h : IsUnit ((witt_eval_hom_witt_vector_polynomial_idioms p K x den).coeff 0)) (r : local_chart_data_theta_series_lie_algebra K n α) :
    lift_to_away_ring p K n den hn x h (algebraMap _ _ r) = ev K (fun _ : α => n) x r := by
  rw [lift_to_away_ring, IsLocalization.liftAlgHom_apply, IsLocalization.lift_eq]
  rfl

theorem ev_decompose_via_lift [CharP (away_ring_witt_polynomial_evaluation p K n den) p] (hn : 0 < n) {S : Type} [CommRing S]
    [Algebra K S]
    (x : valuation_ring_structure p (α ⊕ β) S) (h : IsUnit ((witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den).coeff 0))
    (h_aeval_eq_zero : ∀ l, witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den * x (.inr l) = witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) (num l))
    (A : local_chart_data_theta_series_lie_algebra K n (α ⊕ β)) :
    ev K _ x A = lift_to_away_ring p K n den hn (x ∘ .inl) h (ev K _ (num_witt_extended p K n den num) A) := by
  set ψ := lift_to_away_ring p K n den hn (x ∘ .inl) h
  have h_generic : ∀ a, WittVector.truncate n (valuation_ring_structure.map ψ.toRingHom (numerator_witt_in_away p K n den) a) =
      WittVector.truncate n (x (.inl a)) := by
    intro a
    have e : valuation_ring_structure.map ψ.toRingHom (numerator_witt_in_away p K n den) a =
        valuation_ring_structure.map (ev K (fun _ : α => n) (x ∘ .inl)).toRingHom (teichm_ller_lift p (fun _ : α => n) K) a := by
      refine WittVector.ext fun j => ?_
      simp only [valuation_ring_structure.map, numerator_witt_in_away, WittVector.map_coeff]
      exact lift_agrees_on_algebraMap p K n den hn _ h _
    rw [e, truncate_n_map_ghostComp_eq]
    rfl
  have hP : ∀ P, WittVector.truncate n
      (WittVector.map ψ.toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) P)) =
      WittVector.truncate n (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) P) := fun P => by
    rw [witt_poly_map_commute]
    exact witt_poly_truncation_well_defined n _ _ h_generic P
  have key : ∀ l, WittVector.truncate n (valuation_ring_structure.map ψ.toRingHom (num_witt_extended p K n den num) l) =
      WittVector.truncate n (x l) := by
    rintro (a | l)
    · exact h_generic a
    · have hinv : WittVector.truncate n (WittVector.map ψ.toRingHom ↑(unit_in_away_ring p K n den)⁻¹) *
          WittVector.truncate n (witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den) = 1 := by
        have hu1 : (↑(unit_in_away_ring p K n den) : WittVector p (away_ring_witt_polynomial_evaluation p K n den)) =
            witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) den := WittVector.coe_mkUnit _
        rw [← hP, ← hu1, ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one]
      have e : valuation_ring_structure.map ψ.toRingHom (num_witt_extended p K n den num) (.inr l) =
          WittVector.map ψ.toRingHom ↑(unit_in_away_ring p K n den)⁻¹ *
            WittVector.map ψ.toRingHom (witt_eval_hom_witt_vector_polynomial_idioms p K (numerator_witt_in_away p K n den) (num l)) := map_mul _ _ _
      rw [e, map_mul, hP, ← h_aeval_eq_zero l, map_mul, ← mul_assoc, hinv, one_mul]
  rw [← eval_comp_ring_hom, eval_congr_on_vars n x (valuation_ring_structure.map ψ.toRingHom (num_witt_extended p K n den num))]
  intro l j hj
  have := congrArg (fun w => TruncatedWittVector.coeff ⟨j, hj⟩ w) (key l)
  simpa only [WittVector.coeff_truncate] using this.symm

end Universal

theorem instance_schanuel_height_main : poly_eval_specialization := by
  intro p _ K α β S _ _ _ _ n den num x A hn hinj h0 h_aeval_eq_zero hA
  have hu : IsUnit ((witt_eval_hom_witt_vector_polynomial_idioms p K (x ∘ .inl) den).coeff 0) := isUnit_iff_ne_zero.mpr h0
  have : Nontrivial (away_ring_witt_polynomial_evaluation p K n den) :=
    (lift_to_away_ring p K n den hn _ hu).toRingHom.domain_nontrivial
  have : CharP (away_ring_witt_polynomial_evaluation p K n den) p :=
    charP_of_injective_algebraMap (algebraMap K _).injective p
  have house_zero_eq_zero_house_function_and_theta_polynomials : ev K _ (num_witt_extended p K n den num) A = 0 := by
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj (Submonoid.powers (denominator_coeff_zero p K n den))
      (ev K _ (num_witt_extended p K n den num) A)
    have h1 := congrArg (lift_to_away_ring p K n den hn _ hu) hrm
    rw [map_mul, ← ev_decompose_via_lift p K n den num hn x hu h_aeval_eq_zero A, hA, zero_mul, lift_agrees_on_algebraMap] at h1
    have hr : r = 0 := hinj (by rw [← h1, map_zero])
    rw [hr, map_zero] at hrm
    exact (IsLocalization.map_units _ m).mul_left_eq_zero.mp hrm
  intro S' _ _ x' k_nonneg_2 aeval_vanishes
  rw [ev_decompose_via_lift p K n den num hn x' (isUnit_iff_ne_zero.mpr k_nonneg_2) aeval_vanishes A, house_zero_eq_zero_house_function_and_theta_polynomials, map_zero]

end witt_polynomial_evaluation

open witt_polynomial_evaluation in
theorem witt_filtration_implies_evaluation_vanishing : witt_polynomial_evaluation := fun _ => instance_schanuel_height_main

end bounded_height_framework_2.witt_vector_valuation_filtration
