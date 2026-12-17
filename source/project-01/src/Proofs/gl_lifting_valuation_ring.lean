import Proofs.diophantine_axiom_framework
set_option autoImplicit false

noncomputable section

open MvPolynomial derivation_frame_existence

namespace ideal_saturation_main_theorems

namespace bounded_approximation_properties_2
variable {s N d : ℕ} {A B K : Type} [CommRing A] [CommRing B] [Field K]

theorem val_surjective_onto_L (O : ValuationSubring K) {x : K} : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  rw [← O.valuation_le_one_iff, ← O.valuation_le_one_iff, map_inv₀]
  refine ⟨fun h => ⟨fun z => by simp [z] at h, h.le, by rw [h, inv_one]⟩, fun ⟨a, b, c⟩ => le_antisymm b ?_⟩
  exact (inv_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 a))).1 c

theorem sigma_tendsto_at_top (O : ValuationSubring K) {F : approximate_eigen_valuation s N K} (h : F ≠ 0) :
    ∃ α, F.coeff α ≠ 0 ∧ ∀ β, (C (F.coeff α)⁻¹ * F).coeff β ∈ O := by
  obtain ⟨α, m, e⟩ := F.support.exists_max_image (fun α => O.valuation (F.coeff α)) (support_nonempty.2 h)
  have z := mem_support_iff.1 m
  refine ⟨α, z, fun β => ?_⟩
  rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 ((map_ne_zero _).2 z)), mul_one]
  by_cases b : β ∈ F.support
  · exact e β b
  · simp [notMem_support_iff.1 b]

theorem gen_monotone_span {J J' : Type} {G : J → exponential_map_posdef N A} {G' : J' → exponential_map_posdef N A}
    (h : Submodule.span A (Set.range G) ≤ Submodule.span A (Set.range G')) : gen G ≤ gen G' :=
  Ideal.span_le.2 fun _ m => Submodule.span_subset_span A (exponential_map_posdef N A) _ (h (Submodule.subset_span m))

theorem comap_ideal_stability (k : saturation_axioms) (ψ : A →+* B) {I : Ideal (exponential_map_posdef N B)} (h : saturation_2 I = I) :
    saturation_2 (I.comap (map ψ)) = I.comap (map ψ) :=
  le_antisymm (fun f m => Ideal.mem_comap.2 (h.le fun l => (m l).imp fun e p => by
    simpa using Ideal.mem_comap.1 p)) (k N A _).1

theorem gen_commutes_with_ring_map (k : d_operator_axioms) (ψ : A →+* B) (F : approximate_eigen_valuation s N A) : gen (logHeight_sum_bound d (map ψ F)) = (gen (logHeight_sum_bound d F)).map (map ψ) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  have : logHeight_sum_bound d (map ψ F) = map ψ ∘ logHeight_sum_bound d F := funext fun β => MvPolynomial.ext _ _ fun α => by
    rw [h, Function.comp_apply, coeff_map, coeff_map, h]
  rw [this, gen, gen, Ideal.map_span, Set.range_comp]

theorem det_scalar_mul (k : d_operator_axioms) (u : A) (F : approximate_eigen_valuation s N A) : gen (logHeight_sum_bound d (C u * F)) ≤ gen (logHeight_sum_bound d F) := by
  obtain ⟨e, -, h⟩ := (k s N d).1
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun β => ?_)
  have : logHeight_sum_bound d (C u * F) β = C u * logHeight_sum_bound d F β := MvPolynomial.ext _ _ fun α => by rw [h, coeff_C_mul, coeff_C_mul, h]
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨β, rfl⟩)

theorem move_equivariance_under_gl (k : diophantine_full_statement_extends_hypotheses) {F : approximate_eigen_valuation s N A} (h : support_bounded_by_degree_ideal_saturation_main_theorems d F) (u : Aˣ) (g : GL (Fin N) A) :
    witt_ideal d (C (u : A) * matrix_substitution_polynomial g.val F) = move g (witt_ideal d F) := by
  have a : gen (logHeight_sum_bound d (C (u : A) * matrix_substitution_polynomial g.val F)) = gen (logHeight_sum_bound d (matrix_substitution_polynomial g.val F)) := le_antisymm (det_scalar_mul k.logHeight_sum_bound _ _) (by
    have := det_scalar_mul (d := d) k.logHeight_sum_bound (u⁻¹ : Aˣ).val (C (u : A) * matrix_substitution_polynomial g.val F)
    rwa [← mul_assoc, ← C_mul, Units.inv_mul, C_1, one_mul] at this)
  have b := ((k.logHeight_sum_bound s N d).2 A F h).2.1 g
  have c := k.move N A (gen (logHeight_sum_bound d F)) g
  rw [witt_ideal, witt_ideal, a, le_antisymm (gen_monotone_span b.le) (gen_monotone_span b.ge), c.2.2.2.2.1, c.2.2.2.1]

theorem lift (O : ValuationSubring K) (g : GL (Fin N) K) (h : ∀ i j, g.val i j ∈ O ∧ (g⁻¹).val i j ∈ O) :
    ∃ g₀ : GL (Fin N) O, g₀.val.map O.subtype = g.val := by
  have e : ∀ (a b : Matrix (Fin N) (Fin N) O), a.map O.subtype * b.map O.subtype = 1 → a * b = 1 := fun a b p =>
    Matrix.map_injective (f := O.subtype) Subtype.val_injective (by
      show (a * b).map O.subtype = (1 : Matrix (Fin N) (Fin N) O).map O.subtype
      rw [Matrix.map_mul, p, Matrix.map_one _ (map_zero _) (map_one _)])
  exact ⟨⟨.of fun i j => ⟨_, (h i j).1⟩, .of fun i j => ⟨_, (h i j).2⟩, e _ _ g.mul_inv, e _ _ g.inv_mul⟩, rfl⟩

theorem map_subst_comm (ψ : A →+* B) (g : Matrix (Fin N) (Fin N) A) (f : exponential_map_posdef N A) :
    map ψ (subst g f) = subst (g.map ψ) (map ψ f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q a b => simp only [subst, map_add] at a b ⊢; rw [a, b]
  | mul_X p i a => simp only [subst, map_mul] at a ⊢; rw [a]; simp

theorem move_comap_interaction (k : gl_action_axioms) (ψ : A →+* B) (g₀ : GL (Fin N) A) (g : GL (Fin N) B) (e : g₀.val.map ψ = g.val)
    (I : Ideal (exponential_map_posdef N B)) : (move g I).comap (map ψ) = move g₀ (I.comap (map ψ)) := by
  have a : move g₀⁻¹ ((move g I).comap (map ψ)) = I.comap (map ψ) := Ideal.ext fun f => by
    rw [← (k N A _ g₀).2.1, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1, Ideal.mem_comap, Ideal.mem_comap, map_subst_comm, e,
      (k N B I g).2.1]
  rw [← a, (k N A _ g₀⁻¹).2.2.1, inv_mul_cancel, (k N A _ g₀).1]

end bounded_approximation_properties_2

open bounded_approximation_properties_2 in
theorem main_theorem_implication_chain_ideal_saturation_main_theorems : diophantine_full_statement_extends_hypotheses → flat_implies_good_prime_chain → integral_span → stable_form_properties := by
  intro k F_gl_action_compat orbit_set_is_closed s N n d a b K _ O F mu
  have d_tau_bound_inequality : ∀ (L : Type) [Field L] (G : approximate_eigen_valuation s N L), saturation_2 (witt_ideal d G) = witt_ideal d G := fun L _ G => (k.sat N L _).2.1
  refine ⟨fun z => ⟨?_, fun m => ⟨⟨fun _ => trivial, ?_⟩, ?_⟩⟩, move_equivariance_under_gl k mu, fun ⟨⟨p1, α, p2⟩, m⟩ =>
    ⟨⟨⟨p1, α, p2⟩, _, ?_, F_gl_action_compat N n d a b O _ m fun u f u0 h => ?_, m.canonical⟩, fun u g u1 h => ?_, fun L _ _ O' e => ?_⟩⟩
  · obtain ⟨α, q, r⟩ := sigma_tendsto_at_top O z
    exact ⟨Units.mk0 _ (inv_ne_zero q), r, α, by rw [Units.val_mk0, coeff_C_mul, inv_mul_cancel₀ q, map_one]⟩
  · obtain ⟨α, q, -⟩ := sigma_tendsto_at_top O z
    exact ⟨α, (val_surjective_onto_L ⊤).2 ⟨q, trivial, trivial⟩⟩
  · let ψ : K →+* (⊤ : ValuationSubring K) := (RingHom.id K).codRestrict _ fun _ => trivial
    have e : (witt_ideal d F).map (map ψ) = (witt_ideal d F).comap (map (⊤ : ValuationSubring K).subtype) :=
      le_antisymm (Ideal.map_le_iff_le_comap.2 fun f q => by
        rw [Ideal.mem_comap, Ideal.mem_comap, map_map, show (⊤ : ValuationSubring K).subtype.comp ψ = RingHom.id K from rfl, map_id]
        exact q) fun f q => by
          have := Ideal.mem_map_of_mem (map ψ) (Ideal.mem_comap.1 q)
          rwa [map_map, show ψ.comp (⊤ : ValuationSubring K).subtype = RingHom.id _ from rfl, map_id] at this
    have := ((k.sat N K _).2.2.2.2.2.2 _ ψ).2.2.2.2 n d a b m
    rwa [e, comap_ideal_stability k.sat _ (d_tau_bound_inequality K F)] at this
  · rw [(orbit_set_is_closed N K K O O (RingHom.id O) _ fun _ => rfl).1, d_tau_bound_inequality]
  · rw [Ideal.mem_comap, map_mul, map_C] at h
    exact (Ideal.unit_mul_mem_iff_mem _ ((Ne.isUnit fun z => u0 (Subtype.ext z)).map C)).1 h
  · obtain ⟨u0, primrec_snd_unpair, -⟩ := (val_surjective_onto_L O).1 u1
    obtain ⟨g₀, e⟩ := lift O g h
    have it := fun G : approximate_eigen_valuation s N K => (k.matrix_substitution_polynomial s N K G).2.2.2.2.2.2.2.2.1 O.toSubring
    have make_tuple : ∀ c, matrix_substitution_polynomial (g⁻¹).val (C c * (C u * matrix_substitution_polynomial g.val F)) = C (c * u) * F := fun c => by
      rw [← mul_assoc, ← C_mul, (k.matrix_substitution_polynomial s N K _).2.2.1, (k.matrix_substitution_polynomial s N K _).2.1, Units.mul_inv, (k.matrix_substitution_polynomial s N K _).1]
    have choice_I2_lower_bound : ∀ β, (C u * matrix_substitution_polynomial g.val F).coeff β ∈ O := fun β => by
      rw [coeff_C_mul]
      exact mul_mem primrec_snd_unpair (it F g.val p1 (fun i j => (h i j).1) β)
    refine ⟨⟨choice_I2_lower_bound, ?_⟩, ?_⟩
    · obtain ⟨β, q, r⟩ := sigma_tendsto_at_top O (F := C u * matrix_substitution_polynomial g.val F) fun z => by
        have := make_tuple 1
        rw [z, mul_zero, matrix_substitution_polynomial, map_zero, one_mul] at this
        refine ((val_surjective_onto_L O).1 p2).1 ?_
        rw [(mul_eq_zero.1 this.symm).resolve_left (C_ne_zero.2 u0)]
        simp
      have := it _ (g⁻¹).val r (fun i j => (h i j).2) α
      rw [make_tuple, coeff_C_mul] at this
      replace this := (O.valuation_le_one_iff _).2 this
      rw [map_mul, map_mul, u1, p2, mul_one, mul_one] at this
      exact ⟨β, (val_surjective_onto_L O).2 ⟨q, choice_I2_lower_bound β, (O.valuation_le_one_iff _).1 this⟩⟩
    · have := move_equivariance_under_gl k mu (Units.mk0 u u0) g
      rw [Units.val_mk0] at this
      rw [this, move_comap_interaction k.move _ g₀ g e]
      exact (k.gl_action_preserves_val N n a b O _ g₀).2 d m
  · have up : ∀ x ∈ O, algebraMap K L x ∈ O' := fun x q => ValuationSubring.mem_comap.1 (e.ge q)
    obtain ⟨field_extension_valuation_closure, existence_of_t_and_pi, ev_negation_identity⟩ := (val_surjective_onto_L O).1 p2
    refine ⟨⟨fun β => by rw [coeff_map]; exact up _ (p1 β), α, ?_⟩, ?_⟩
    · rw [coeff_map]
      exact (val_surjective_onto_L O').2 ⟨(map_ne_zero _).2 field_extension_valuation_closure, up _ existence_of_t_and_pi, by rw [← map_inv₀]; exact up _ ev_negation_identity⟩
    · let f : O →+* O' := ((algebraMap K L).comp O.subtype).codRestrict O' fun x => up _ x.2
      have e1 : witt_ideal d (map (algebraMap K L) F) = (witt_ideal d F).map (map (algebraMap K L)) := by
        rw [witt_ideal, witt_ideal, gen_commutes_with_ring_map k.logHeight_sum_bound, (k.field N K L _).2.1]
      have := ((k.sat N O _).2.2.2.2.2.2 _ f).2.2.2.2 n d a b m
      rwa [← (orbit_set_is_closed N K L O O' f _ fun _ => rfl).2, ← e1, comap_ideal_stability k.sat _ (d_tau_bound_inequality L _)] at this

end ideal_saturation_main_theorems
