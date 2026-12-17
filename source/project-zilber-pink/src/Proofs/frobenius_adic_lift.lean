import Proofs.congruence_mod_p_filtration
import Proofs.frobenius_adic_lifting

set_option autoImplicit false
noncomputable section
namespace almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
open Matrix filtration_structure_module_map_teichmuller_2 filtration_structure_module_map_teichmuller_2.filtration_structure_filtration_weight_decomposition
open frobenius_lift_framework (graded_structure)
open Lie (is_good_transform)
open algebraic_group_decomposition (G approx_condition_A unit_separated_ring)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : graded_structure n l} {μ : Fin l → ℤ} {Λ : algebraic_group_decomposition.lie_algebra_basis_structure l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : sq_matrix n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : project_onto_lie_g p A ≤ (project_onto_lie_g p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem smul_zero_is_zero (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ project_onto_lie_g p A, f a = 0 := fun a g => by simpa [project_onto_lie_g, z] using pm f g
theorem identity_is_lift : induces_etale_map_mod_p p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem p_etale_comp {i' : B →+* T} (h : induces_etale_map_mod_p p i) (h' : induces_etale_map_mod_p p i') : induces_etale_map_mod_p p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem lift_frobenius_quotient (l : Lift p φ) (i : A →+* B) (x) : mk (project_onto_lie_g p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem lift_ring_hom_unique (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (P : p_adic_complete_regular p B) (e : induces_etale_map_mod_p p i) (Q : p_adic_complete_regular p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (project_onto_lie_g p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem lift_commutes_with_frobenius (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (P : p_adic_complete_regular p B) (e : induces_etale_map_mod_p p i) (Q : p_adic_complete_regular p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  lift_ring_hom_unique el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (lift_frobenius_quotient l' (RingHom.id T) (z x)).trans (lift_frobenius_quotient l z x).symm)
theorem lift_exists_congruence_adic_lifting (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (P : p_adic_complete_regular p B) (e : induces_etale_map_mod_p p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((frobenius_ring_hom hp p_zero_in_quotient).comp (mk _))
    (RingHom.ext fun x => (lift_frobenius_quotient l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : etale_mod_p_lifting) (P : p_adic_complete_regular p A) {f : A ⧸ project_onto_lie_g p A →+* T} (e : f.Etale) (proper_subgroup_existence : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ project_onto_lie_g p B), p_adic_complete_regular p B ∧ induces_etale_map_mod_p p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ project_onto_lie_g p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have integrality_conditions_main : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, integrality_conditions_main]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, adic_complete_finite i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp proper_subgroup_existence).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, integrality_conditions_main⟩

structure structure_factorization_bound (p : ℕ) (H : graded_structure n l) (Λ : algebraic_group_decomposition.lie_algebra_basis_structure l) (φ : A →+* A) (u : sq_matrix n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : sq_matrix n B) :
    Prop where
  pad : p_adic_complete_regular p B
  etale_and_subring : induces_etale_map_mod_p p i
  fin : i.Finite
  p_lifts_to_ring : Lift p ψ
  mapped_G_satisfies_condition : ψ.comp i = i.comp φ
  aut : weight_condition_and_lattice_diff H Λ h
  one : has_relatively_compact_range p j h 1
  eq : has_relatively_compact_range p k (h.map ψ * u.map i) h
  surjectivity_alpha : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, p_adic_complete_regular p T → Lift p χ → χ.comp y = y.comp φ → weight_condition_and_lattice_diff H Λ ε → has_relatively_compact_range p j ε 1 →
    has_relatively_compact_range p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ has_relatively_compact_range p k (h.map z) ε
theorem map_one_eq_one_congruence_adic_lifting (f : A →+* B) : (1 : sq_matrix n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem structure_factorization_bound.comp (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : structure_factorization_bound p H Λ φ u 0 k i ψ h) (b : structure_factorization_bound p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : structure_factorization_bound p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : sq_matrix n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, p_etale_comp a.etale_and_subring b.etale_and_subring, b.fin.comp a.fin, b.p_lifts_to_ring, (congrArg (·.comp i) b.mapped_G_satisfies_condition).trans (congrArg i'.comp a.mapped_G_satisfies_condition),
    bounded_mul_F b.aut (map_weight_support_and_adic_conditions_3 a.aut _), congruence_mod_p_zero_trivial, t h' b.mapped_G_satisfies_condition ▸ block_diagonal_map_mul b.eq congruence_mod_p_k_reflexive, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.surjectivity_alpha F f z
    obtain ⟨f, rfl, x'⟩ := b.surjectivity_alpha F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, total_scale⟩, root_of_unity_or_theta⟩ := a.un S χ y ε P l c v congruence_mod_p_zero_trivial (congruence_mod_p_k_weakening k.le_succ w)
  have c' := lift_commutes_with_frobenius el hp a.pad a.etale_and_subring P a.p_lifts_to_ring l a.mapped_G_satisfies_condition c
  have az := map_weight_support_and_adic_conditions_3 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', weight_condition_and_lattice_diff H Λ ε' ∧ ε' * h.map z = ε := ⟨_, bounded_mul_F v (action_inverse_id az), nonsing_inv_mul_cancel_right _ _ (bounded_det_F az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨one_le_y_x, y2⟩, h_eventual_log_bound⟩ := b.un S χ z ε P l c' v' (congruence_mod_p_k_cancellation (bounded_det_F az) (by rw [one_mul]; exact equiv_symm_divisibility_relation_filtration total_scale)) (congruence_mod_p_k_cancellation (bounded_det_F az) w)
  refine ⟨z', ⟨congrArg (·.comp i) one_le_y_x, by rw [Matrix.map_mul]; exact block_diagonal_map_mul y2 (one_le_y_x ▸ congruence_mod_p_k_reflexive)⟩, fun h_inductive_2 ⟨x1, c0_prime_bound⟩ => ?_⟩
  rw [Matrix.map_mul] at c0_prime_bound
  have o := block_diagonal_map_mul (prod_X_sub_C_map b.one h_inductive_2) (congruence_mod_p_k_reflexive (g := (h.map i').map h_inductive_2))
  rw [map_one_eq_one_congruence_adic_lifting, one_mul] at o
  obtain rfl : h_inductive_2.comp i' = z := root_of_unity_or_theta _ ⟨x1, equiv_trans_divisibility_relation_filtration (equiv_symm_divisibility_relation_filtration o) (congruence_mod_p_k_weakening k.le_succ c0_prime_bound)⟩
  exact h_eventual_log_bound _ ⟨rfl, congruence_mod_p_k_cancellation (bounded_det_F az) c0_prime_bound⟩

def witt_trunc_lift (p k c : ℕ) (v : sq_matrix n A) : sq_matrix n A := (c : A) • 1 + (p : A) ^ k • v
theorem witt_trunc_lift_map (v : sq_matrix n A) (f : A →+* B) : (witt_trunc_lift p k c v).map f = witt_trunc_lift p k c (v.map f) := Matrix.ext fun a b => by
  simp [witt_trunc_lift, one_apply, apply_ite f]
theorem witt_trunc_equiv_mod_p (r : IsRegular (p : A)) : has_relatively_compact_range p (k + 1) (witt_trunc_lift p k c g) (witt_trunc_lift p k c g') ↔ g.map (mk (project_onto_lie_g p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [witt_trunc_lift, witt_trunc_lift, add_sub_add_left_eq_sub, ← smul_sub]
  exact (regular_element_span_power_iff r).trans Ideal.Quotient.eq.symm
theorem rel (ex : etale_mod_p_lifting) (el : formal_etale_algebraic_uniqueness) (hp : p.Prime) (γ : unit_separated_ring H A) (P : p_adic_complete_regular p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], sq_matrix n T → ι → sq_matrix n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : sq_matrix n A} (psi_alpha : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, has_relatively_compact_range p (k + 1) (witt_trunc_lift p k c v * u.map y) (witt_trunc_lift p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : sq_matrix n T), unit_separated_ring H T → p_adic_complete_regular p T →
      (weight_condition_and_lattice_diff H Λ ((witt_trunc_lift p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (project_onto_lie_g p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], has_relatively_compact_range p k 1 ((c : T) • (1 : sq_matrix n T)))
    (surjectivity_alpha : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ witt_trunc_lift p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : sq_matrix n B), structure_factorization_bound p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, etale_and_subring, proper_subgroup_existence, x0, e0, un⟩ := frobenius_twist_existence hp p_zero_in_quotient e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, psi_alpha, map_one_eq_one_congruence_adic_lifting]) fun T _ y v => st T (y.comp (mk _)) v (char_p_preserved p_zero_in_quotient y)
  obtain ⟨B, _, i, q, r, Q, et', h_fg_submodule, sq, adjusted_quadratic_form, integrality_conditions_main⟩ := up ex P etale_and_subring proper_subgroup_existence
  obtain ⟨ψ, h_indep_pair_22, n_complement⟩ := lift_exists_congruence_adic_lifting el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : sq_matrix n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have p_adic_val : v.map (mk (project_onto_lie_g p B)) = (v.map q).map r := by rw [← integrality_conditions_main]; rfl
  obtain ⟨h, recursive_sequence_def, hh⟩ := lift_congruent_integral_element (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [p_adic_val, nat, x0, Matrix.map_zero _ (map_zero _)])
  have ceil_t_pow : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : sq_matrix n T}, p_adic_complete_regular p T → Lift p χ → has_relatively_compact_range p (k + 1) ε (witt_trunc_lift p k c x) →
      (has_relatively_compact_range p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (project_onto_lie_g p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := equiv_trans_divisibility_relation_filtration (block_diagonal_map_mul (witt_trunc_lift_map x χ ▸ prod_X_sub_C_map a χ) congruence_mod_p_k_reflexive) (ms T y _)
    have : (x.map χ).map (mk (project_onto_lie_g p T)) = (x.map (mk (project_onto_lie_g p T))).map (· ^ p) := Matrix.ext fun _ _ => lift_frobenius_quotient l (RingHom.id T) _
    rw [equiv_iff_matrix_eq, equiv_iff_matrix_eq.1 b, equiv_iff_matrix_eq.1 a, ← equiv_iff_matrix_eq, witt_trunc_equiv_mod_p P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', h_fg_submodule, h_indep_pair_22, n_complement, recursive_sequence_def, equiv_trans_divisibility_relation_filtration (congruence_mod_p_k_weakening k.le_succ hh) (equiv_trans_divisibility_relation_filtration (adjugate_identity_with_exponential.2 ⟨v, rfl⟩) (equiv_symm_divisibility_relation_filtration (one B))),
    (ceil_t_pow i Q h_indep_pair_22 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := submodule_eq_image_of_mul_vec (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← adjusted_quadratic_form, ← RingHom.comp_assoc, integrality_conditions_main, ← p_adic_val] at this
  · obtain ⟨x, x1, c0_prime_bound, n0_times_c0_cubed_bound⟩ := surjectivity_alpha F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (smul_zero_is_zero z y)) x x1 c0_prime_bound
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, adjusted_quadratic_form, ← RingHom.comp_assoc, s1]; rfl,
      by rw [map_eq_of_congruent_mod_p_pow hh z, witt_trunc_lift_map]; exact (congrArg (witt_trunc_lift p k c) s2).symm ▸ n0_times_c0_cubed_bound⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = witt_trunc_lift p k c x := adjugate_identity_with_exponential.1 (equiv_trans_divisibility_relation_filtration o (one T))
  obtain ⟨s, ⟨s1, s2⟩, trace_zero_sl2_subalgebra⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (map_weight_support_and_adic_conditions_3 a _)) ((ceil_t_pow y Q' l' congruence_mod_p_k_reflexive).1 b)
  obtain ⟨z, ⟨integer_matrix_one, total_scale⟩, root_of_unity_or_theta⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, adjusted_quadratic_form, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, has_relatively_compact_range p (k + 1) (h.map z) (witt_trunc_lift p k c x) ↔ v.map ((mk (project_onto_lie_g p T)).comp z) = x.map (mk _) := fun z => by
    rw [equiv_iff_matrix_eq, equiv_iff_matrix_eq.1 (prod_X_sub_C_map hh z), ← equiv_iff_matrix_eq, witt_trunc_lift_map, witt_trunc_equiv_mod_p Q'.1]; rfl
  refine ⟨z, ⟨total_scale, (t z).2 (by rw [integer_matrix_one]; exact s2)⟩, fun z' ⟨one_le_y_x, y2⟩ => root_of_unity_or_theta _ ⟨?_, one_le_y_x⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (project_onto_lie_g p T)).comp z' := by rw [RingHom.comp_assoc, integrality_conditions_main]; rfl
  rw [← m, trace_zero_sl2_subalgebra ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← adjusted_quadratic_form, ← RingHom.comp_assoc, m, RingHom.comp_assoc, one_le_y_x]; rfl

end almost_complex_lattice_automorphic.pade_approximation_main.congruence_adic_lifting
