import Proofs.etale_derivation_lift
import Proofs.derivation_jacobian

namespace bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
open unramified_derivation_lifts MvPolynomial Function
namespace trivial_proposition_a8

variable {A P B k : Type} [CommRing A] [CommRing P] [CommRing B] [Algebra A P] [Algebra A B] [Field k] [Algebra A k]
  [Algebra P k] [IsScalarTower A P k]

theorem existence_of_etale_quotient_with_derivations {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → P} {d : ι → Derivation A P P} (hc : flat_data_structure x d)
    (y : ι → P) {a b : ι} (hab : a ≠ b) (left_kernel_of_one_minus_eps : algebraMap P k (derivative_product d y) ≠ 0)
    (hy : ∀ l, l ≠ a → l ≠ b → algebraMap P k (y l) = 0) (ev : P →ₐ[A] B) (homogeneous_form_eval_diophantine_approximation_main_2 : Surjective ev) (g : P)
    (hk : RingHom.ker ev.toRingHom = Ideal.span (insert g (y '' {l | l ≠ a ∧ l ≠ b}))) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra P S) (_ : Algebra A S) (_ : Algebra S k) (_ : IsScalarTower A P S)
      (_ : IsScalarTower P S k) (_ : IsScalarTower A S k) (e : Fin 2 → Derivation A S S)
      (ψ : B →ₐ[A] S ⧸ Ideal.span {algebraMap P S g}), ψ.toRingHom.Etale ∧
        (∀ p, ψ (ev p) = Ideal.Quotient.mk _ (algebraMap P S p)) ∧ (∀ l, l ≠ a → l ≠ b → algebraMap P S (y l) = 0) ∧
          flat_data_structure (fun i => algebraMap P S (y (![a, b] i))) e ∧ IsUnit (algebraMap P S (derivative_product d y)) := by
  obtain ⟨T, _, _, _, _, het, d', ρ, hc', hu⟩ : ∃ (T : Type) (_ : CommRing T) (_ : Algebra P T) (_ : Algebra A T)
      (_ : IsScalarTower A P T) (_ : Algebra.Etale P T) (d' : ι → Derivation A T T) (_ : T →ₐ[P] k),
      flat_data_structure (fun i => algebraMap P T (y i)) d' ∧ IsUnit (algebraMap P T (derivative_product d y)) := by
    obtain ⟨d', hc'⟩ := hc.adjoin_inverse_eval y
    exact ⟨Localization.Away (derivative_product d y), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, d',
      IsLocalization.Away.liftAlgHom (f := Algebra.ofId P k) (derivative_product d y) left_kernel_of_one_minus_eps.isUnit, hc',
      IsLocalization.Away.algebraMap_isUnit _⟩
  obtain ⟨e, he⟩ := step_indicator_diff_orthogonal_pair_lattice_steps hc' hab
  let I := Ideal.span ((fun i => algebraMap P T (y i)) '' {l | l ≠ a ∧ l ≠ b})
  have h0 : ∀ l, l ≠ a → l ≠ b → algebraMap P (T ⧸ I) (y l) = 0 := fun l h1 h2 =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨l, ⟨h1, h2⟩, rfl⟩)
  let ρ' : (T ⧸ I) →ₐ[P] k := Ideal.Quotient.liftₐ I ρ (Ideal.span_le (I := RingHom.ker ρ).mpr (by
    rintro _ ⟨l, hl, rfl⟩
    exact (ρ.commutes _).trans (hy l hl.1 hl.2)))
  algebraize [ρ'.toRingHom]
  have : IsScalarTower P (T ⧸ I) k := .of_algebraMap_eq fun p => (ρ'.commutes p).symm
  have H : RingHom.ker ev.toRingHom ≤ RingHom.ker (IsScalarTower.toAlgHom A P
      ((T ⧸ I) ⧸ Ideal.span {algebraMap P (T ⧸ I) g})).toRingHom := by
    rw [hk, Ideal.span_le]
    rintro _ (rfl | ⟨l, hl, rfl⟩)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr ((h0 l hl.1 hl.2).symm ▸ Ideal.zero_mem _)
  refine ⟨T ⧸ I, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, this,
    .of_algebraMap_eq fun r => ((ρ'.restrictScalars A).commutes r).symm, e, AlgHom.liftOfSurjective ev homogeneous_form_eval_diophantine_approximation_main_2 _ H,
    etale_stability_under_base_change (algebraMap P T) ev.toRingHom ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk I)) _
      (RingHom.etale_algebraMap.mpr het) homogeneous_form_eval_diophantine_approximation_main_2 (Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective)
      (RingHom.ext fun p => AlgHom.liftOfSurjective_apply ev homogeneous_form_eval_diophantine_approximation_main_2 _ H p) fun t ht => ?_,
    AlgHom.liftOfSurjective_apply ev homogeneous_form_eval_diophantine_approximation_main_2 _ H, h0, he, hu.map (Ideal.Quotient.mk I)⟩
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (Ideal.Quotient.eq_zero_iff_mem.mp ht)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have h1 : t - s * algebraMap P T g ∈ I := Ideal.Quotient.eq.mp hs.symm
  rw [hk, Ideal.map_span, Set.image_insert_eq, Set.image_image, Ideal.mem_span_insert]
  exact ⟨s, _, h1, by ring⟩

theorem h_vanishes_on_U [IsDedekindDomain A] [IsAlgClosed k] [Algebra P B] [Algebra B k] [IsScalarTower A P B]
    [IsScalarTower P B k] [IsScalarTower A B k] {n : ℕ} {x : Fin (n + 1) → P} {d : Fin (n + 1) → Derivation A P P}
    (hc : flat_data_structure x d) (f : Fin n → P) (homogeneous_form_eval_diophantine_approximation_main_2 : Surjective (algebraMap P B))
    (hk : RingHom.ker (algebraMap P B) = Ideal.span (.range f)) (δ : B → B)
    (hδ : ∀ p, δ (algebraMap P B p) = algebraMap P B (derivative_product d (Fin.cons p f)))
    [Algebra.FormallyUnramified A (B ⧸ Ideal.span (.range δ))] (h0 : ∀ b, algebraMap B k (δ b) = 0) (c : A)
    (hc0 : c ≠ 0) (h : algebraMap A B c ∈ Ideal.span (.range δ)) (π : A)
    (h1 : π ∈ RingHom.ker (algebraMap A k)) (h2 : π ∉ RingHom.ker (algebraMap A k) ^ 2) :
    ∃ m, tale_lift_condition (RingHom.ker (algebraMap B k)) (π ^ m) := by
  have hf : ∀ i, algebraMap P k (f i) = 0 := fun i => by
    rw [IsScalarTower.algebraMap_apply P B k, show algebraMap P B (f i) = 0 from hk.ge (Ideal.subset_span ⟨i, rfl⟩),
      map_zero]
  have left_kernel_of_one_minus_eps : ∀ p, algebraMap P k (derivative_product d (Fin.cons p f)) = 0 := fun p => by
    rw [IsScalarTower.algebraMap_apply P B k, ← hδ, h0]
  have hN : ∀ D : Derivation A P k, (∀ i, D (f i) = 0) → (∀ p, D (derivative_product d (Fin.cons p f)) = 0) → D = 0 := fun D e1 e2 => by
    obtain ⟨D', hD⟩ := derivation_lift_surjective_algebra_map homogeneous_form_eval_diophantine_approximation_main_2 D fun s hs => (derivation_vanishes_on_span_unramified_derivation_lifts D (.range f) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨e1 i, fun m => by rw [Algebra.smul_def, hf, zero_mul]⟩) s (hk.le hs)).1
    have := formally_unramified_derivation_vanishes_on_ideal (.range δ) D' (by
      rintro _ ⟨b, rfl⟩
      refine ⟨?_, fun m => by rw [Algebra.smul_def, h0, zero_mul]⟩
      obtain ⟨p, rfl⟩ := homogeneous_form_eval_diophantine_approximation_main_2 b
      rw [hδ, hD, e2])
    exact Derivation.ext fun s => by rw [← hD, this]; rfl
  obtain ⟨i, u, v, hr⟩ := objective_function hc f left_kernel_of_one_minus_eps hN
  set y : Fin (n + 1) → P := update (Fin.cons u f) i.succ v with hy
  have hab : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  have hy1 : ∀ j, j ≠ i → y j.succ = f j := fun j hj => by simp [hy, hj]
  have hy2 : ∀ p, update (update y 0 p) i.succ (f i) = Fin.cons p f := fun p => by
    rw [hy, update_comm hab.symm, update_idem, Fin.update_cons_zero, ← Fin.cons_update, update_eq_self]
  have hs : Set.range f = insert (f i) (y '' {l | l ≠ 0 ∧ l ≠ i.succ}) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · exact Or.inl (hj ▸ rfl)
      · exact Or.inr ⟨j.succ, ⟨Fin.succ_ne_zero _, by simpa using hj⟩, hy1 j hj⟩
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact ⟨i, rfl⟩
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hl.1
        exact ⟨j, (hy1 j (by simpa using hl.2)).symm⟩
  obtain ⟨S, _, _, _, _, _, _, _, e, ψ, e1, e2, eval_one_neg_three_sum_twelve, eval_one_plus_three_sum_twelve, eval_zero_neg_poly_eq_t_minus_three_sq⟩ := existence_of_etale_quotient_with_derivations hc y hab hr (fun l ha hb => by
    obtain ⟨j, hj⟩ := hs.ge (Or.inr ⟨l, ⟨ha, hb⟩, rfl⟩)
    rw [← hj, hf]) (IsScalarTower.toAlgHom A P B) homogeneous_form_eval_diophantine_approximation_main_2 (f i) (hs ▸ hk)
  replace e2 : ∀ p, ψ (algebraMap P B p) = _ := e2
  have key := fun p => derivation_update_expansion hc y hab eval_one_neg_three_sum_twelve eval_one_plus_three_sum_twelve eval_zero_neg_poly_eq_t_minus_three_sq p (f i)
  simp only [hy2] at key
  let g := algebraMap P S (f i)
  replace key : ∀ p, _ = e 0 g * _ + e 1 g * _ := key
  have level_weight := fun p => (IsScalarTower.algebraMap_apply P S k p).symm
  have hg : algebraMap S k g = 0 := (level_weight _).trans (hf i)
  have hd : ∀ l, algebraMap S k (e l g) = 0 := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · have := congr(algebraMap S k $(key (y i.succ)))
      rw [derivation_double_swap_negation y hab, derivation_swap_trivial_zero y hab.symm] at this
      simpa [level_weight, left_kernel_of_one_minus_eps, hr] using this
    · have := congr(algebraMap S k $(key (y 0)))
      rw [update_eq_self, derivation_swap_trivial_zero y hab] at this
      simpa [level_weight, left_kernel_of_one_minus_eps, hr] using this
  have hH := derivation_jacobian_nonzero_det (k := k) eval_one_plus_three_sum_twelve (fun l => e l g) fun D hD => by
    have := hN (D.compAlgebraMap P) (fun j => ?_) fun p => ?_
    · exact eval_one_plus_three_sum_twelve.ext _ D fun l => congr($this _)
    · change D (algebraMap P S (f j)) = 0
      by_cases hj : j = i
      · rw [hj, eval_one_plus_three_sum_twelve.chain_property D g]; simp [Algebra.smul_def, hd]
      · rw [← hy1 j hj, eval_one_neg_three_sum_twelve _ (Fin.succ_ne_zero _) (by simpa using hj), D.map_zero]
    · change D (algebraMap P S _) = 0
      rw [key]; simp [Algebra.smul_def, hd, hD]
  obtain ⟨T, _, _, φ, ρ, z, m, t1, t2, bound_on_bind_one_pow_lie_lattice_entry_bounds, symplectic_action_implies_matrix_en, height_decrease_and_nor_bound_conclusion⟩ := derivation_associated_element_etale eval_one_plus_three_sum_twelve (IsScalarTower.toAlgHom A S k) g hg hd hH c hc0 (by
    let K := Ideal.span (insert g (.range fun l => e l g))
    have hK : Ideal.span {g} ≤ K := Ideal.span_mono (by simp)
    have : Ideal.span (.range δ) ≤ RingHom.ker ((Ideal.Quotient.factorₐ A hK).comp ψ) := by
      rw [Ideal.span_le]
      rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := homogeneous_form_eval_diophantine_approximation_main_2 b
      change Ideal.Quotient.factorₐ A hK (ψ _) = 0
      rw [hδ, e2, key]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (K.add_mem
        (K.mul_mem_right _ (Ideal.subset_span (Or.inr ⟨0, rfl⟩))) (K.mul_mem_right _ (Ideal.subset_span (Or.inr ⟨1, rfl⟩))))
    have := this h
    rw [RingHom.mem_ker, AlgHom.commutes] at this
    exact Ideal.Quotient.eq_zero_iff_mem.mp this) π h1 h2
  let χ := Ideal.Quotient.liftₐ (Ideal.span {g}) (IsScalarTower.toAlgHom A S k)
    (Ideal.span_le (I := RingHom.ker (algebraMap S k)).mpr (by rintro _ rfl; exact hg))
  refine ⟨m, ?_⟩
  convert submodule_2 g ψ e1 χ φ ρ z (π ^ m) t1 t2 bound_on_bind_one_pow_lie_lattice_entry_bounds symplectic_action_implies_matrix_en height_decrease_and_nor_bound_conclusion using 1
  ext b
  obtain ⟨p, rfl⟩ := homogeneous_form_eval_diophantine_approximation_main_2 b
  rw [RingHom.mem_ker, RingHom.mem_ker, AlgHom.comp_apply, e2, ← IsScalarTower.algebraMap_apply, ← level_weight]
  rfl

end trivial_proposition_a8
open trivial_proposition_a8

theorem trivial_proposition_a8 : prop_a8_implication_chain := by
  rintro - A A' B _ _ _ _ _ _ _ _ _ δ q hq hn ⟨n, Q, hδ⟩ h0 ⟨c, hc0, hc⟩ π h1 h2
  have : Algebra.FormallyUnramified A' (B ⧸ Ideal.span (.range δ)) := hn
  have : Algebra.FormallyUnramified A (B ⧸ Ideal.span (.range δ)) := .comp A A' _
  obtain ⟨k, _, _, ρ, rfl⟩ : ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (ρ : B →+* k), RingHom.ker ρ = q :=
    ⟨AlgebraicClosure q.ResidueField, inferInstance, inferInstance,
      (algebraMap q.ResidueField _).comp (algebraMap B _), by ext; simp [RingHom.mem_ker]⟩
  let ev : MvPolynomial (Fin (n + 1)) A' →ₐ[A] B := (aeval Q.val).restrictScalars A
  let := ev.toRingHom.toAlgebra
  let := ρ.toAlgebra
  let := (ρ.comp ev.toRingHom).toAlgebra
  let := (ρ.comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A (MvPolynomial (Fin (n + 1)) A') B := .of_algebraMap_eq fun a => (ev.commutes a).symm
  have : IsScalarTower A (MvPolynomial (Fin (n + 1)) A') k :=
    .of_algebraMap_eq fun a => congr(ρ $((ev.commutes a).symm))
  have : IsScalarTower (MvPolynomial (Fin (n + 1)) A') B k := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A B k := .of_algebraMap_eq fun _ => rfl
  exact h_vanishes_on_U (k := k) (polynomial_vars_are_etale (A := A) (S := A')) Q.relation Q.aeval_val_surjective
    (Q.ker_eq_ker_aeval_val.symm.trans Q.span_range_relation_eq_ker.symm) δ hδ h0 c hc0 hc π h1 h2

end bounded_height_framework.scheme_height_bounds.extended_scheme_height_properties
