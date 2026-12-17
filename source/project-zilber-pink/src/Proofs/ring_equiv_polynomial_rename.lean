import Proofs.scaled_factorization_equivariance
import Proofs.iterated_tower_bounds
import Proofs.automorphic_form_orbit

set_option autoImplicit false
noncomputable section
namespace fast_growing_bounds_algebraic.pair_factorization_definitions.triple_lift
open almost_complex_lattice_automorphic MvPolynomial analytic_homogeneous_polynomial_framework U.main_hypotheses_bundle_automorphic_transfer_framework_2

theorem compose_single {σ τ R : Type} [CommSemiring R] {f : σ → τ} (i : f.Injective) {P : MvPolynomial σ R} (p : R → Prop) (o : p 0)
    (h : ∀ m, p (P.coeff m)) (m) : p ((rename f P).coeff m) := by
  by_cases e : (rename f P).coeff m = 0
  · rwa [e]
  · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m e
    rw [coeff_rename_mapDomain f i]
    exact h u
theorem ring_equiv_scales_partition {B μ : Type} (σ : ℂ ≃+* ℂ) {Z : B → μ → ℂ} {y y' : B} {s : ℂ} (o : s ≠ 0) (e : σ ∘ Z y = s • Z y') :
    (σ ∘ ·) '' differential_matrix_data {y} Z = differential_matrix_data {y'} Z := by
  have k : ∀ t, σ ∘ (t • Z y) = (σ t * s) • Z y' := fun t => funext fun i =>
    (map_mul σ t _).trans ((congrArg _ (congrFun e i)).trans (mul_assoc _ _ _).symm)
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl : z = y, t, t0, rfl⟩, rfl⟩
    exact ⟨_, rfl, _, mul_ne_zero ((map_ne_zero σ).2 t0) o, k t⟩
  · rintro ⟨z, rfl : z = y', t, t0, rfl⟩
    exact ⟨_, ⟨_, rfl, σ.symm (t / s), (map_ne_zero σ.symm).2 (div_ne_zero t0 o), rfl⟩,
      (k _).trans (by rw [σ.apply_symm_apply, div_mul_cancel₀ _ o])⟩
theorem mulVec_single_diag {ι : Type} (σ : ℂ ≃+* ℂ) {ζ : ℂ} (h : σ ζ = ζ) (x : ι → ℂ) (P : MvPolynomial (Option ι) ℤ) :
    aeval (fun o : Option ι => o.elim ζ (σ ∘ x)) P = σ (aeval (fun o : Option ι => o.elim ζ x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p i a =>
    rw [map_mul, map_mul, map_mul, a, aeval_X, aeval_X]
    cases i
    exacts [congrArg _ h.symm, rfl]
theorem fin : exists_torsion_bound := fun wronskian_growth_bound pa lv n L J M s m sl M0 block_matrix_type l Γ fintype_index => by
  obtain ⟨r, r', Θ, θ, g, ζ, Z, gi, entropy_bound_m, monomial_to_poly, cn⟩ := pa n L J M s m sl M0 block_matrix_type l Γ fintype_index
  have k := s_leq_bound_function s
  obtain ⟨reindex_family_via_equiv_structure_transfer_via_reindexing, el⟩ := lv n L J M (entropy_bound_function s) m ⟨sl.1.trans k, fun a b c => (sl.2 a b c).trans (Int.ofNat_le.2 k)⟩ M0 block_matrix_type (l.trans k) r θ ζ monomial_to_poly
  have im : ∀ y ∈ affine_set L J, ∀ p : (Fin r → ℂ) → Prop, (∀ x ∈ span_membership_set L J θ {y}, p x) ↔ ∀ x ∈ span_membership_set L J Θ {y}, p (x ∘ g) := fun y u p => by
    rw [(cn y u).1, (cn y u).2]
    exact ⟨fun h _ ⟨z, a, t, b, e⟩ => h _ ⟨z, a, t, b, congrArg (· ∘ g) e⟩, fun h _ ⟨z, a, t, b, e⟩ => by
      rw [e]; exact h (t • Z z) ⟨z, a, t, b, rfl⟩⟩
  refine ⟨r', Θ, ζ, entropy_bound_m, fun V c => ⟨wronskian_growth_bound n L J r' Θ _ _ ζ Γ V entropy_bound_m inf_le_left c, fun δ d e K e0 f z matrix_map_K_to_C => ?_⟩,
    fun Γ' a S => ⟨fun ω c => ?_, (el Γ' a S).2⟩⟩
  · have matrix_map_subtype : group_action_separation_structure L J θ (Γ ⊓ tag_of L J M) Θ K (entropy_bound_function s) := ⟨entropy_bound_m.form.imp fun _ u => ⟨u.2.1, u.2.2.1⟩, entropy_bound_m.sep, fun σ fx y u => by
      obtain ⟨𝓔, 𝓧, -, eq⟩ := entropy_bound_m.eqn
      have w := fun P x => mulVec_single_diag (ι := Fin r') σ (fx ζ z) x P
      obtain ⟨y₀, a, b⟩ := (cn y u).1.ge ⟨y, rfl, 1, one_ne_zero, (one_smul _ _).symm⟩
      have h0 := eq.le ⟨y₀, Set.singleton_subset_iff.2 u a, b⟩
      obtain ⟨y', u', b'⟩ : σ ∘ Z y ∈ span_membership_set L J Θ (affine_set L J) := eq.ge ⟨fun P p => (w P _).trans (by rw [h0.1 P p, map_zero]),
        h0.2.imp fun P p => ⟨p.1, (w P _).trans_ne ((map_ne_zero σ).2 p.2)⟩⟩
      obtain ⟨x, hx, t, t0, e⟩ : σ ∘ Z y ∈ differential_matrix_data {y'} Z := (cn y' u').1.le ⟨y', rfl, b'⟩
      rw [show x = y' from hx] at e
      refine ⟨_, u', ?_⟩
      rw [(cn _ u).1, (cn _ u).2, (cn _ u').1, (cn _ u').2]
      exact ⟨ring_equiv_scales_partition σ (Z := fun x => Z x ∘ g) t0 (congrArg (· ∘ g) e), ring_equiv_scales_partition σ t0 e⟩⟩
    obtain ⟨a1, a2, a3⟩ := reindex_family_via_equiv_structure_transfer_via_reindexing Γ ⟨fintype_index.1, fintype_index.2.imp fun _ t => ⟨t.1.trans k, t.2⟩⟩ V c r' Θ δ d e K e0 f z matrix_map_subtype matrix_map_K_to_C
    refine ⟨a1, a2, fun W o => ⟨?_, (a3 W o).2⟩⟩
    obtain ⟨Y, ⟨𝒢, g1, g2⟩, c⟩ := (a3 W o).1
    refine ⟨Y, ⟨rename g '' 𝒢, Set.forall_mem_image.2 fun P p => ⟨(Nat.cast_le.2 (totalDegree_rename_le g P)).trans (g1 P p).1,
      compose_single gi (· ∈ (K : Set ℂ)) K.zero_mem (g1 P p).2⟩, g2.trans (Set.ext fun y => and_congr_right fun u => ?_)⟩, c⟩
    rw [Set.forall_mem_image]
    exact forall₂_congr fun P _ => (im y u (eval · P = 0)).trans (by simp only [eval_rename])
  obtain ⟨η, p, 𝓔, x, y⟩ := (el Γ' a S).1 ω c
  refine ⟨η, p, rename (Option.map g) '' 𝓔, Set.forall_mem_image.2 fun P h => ⟨(totalDegree_rename_le _ P).trans (x P h).1,
    compose_single (Option.map_injective gi) (fun z : ℤ => |z| ≤ _) (abs_zero.trans_le (Int.natCast_nonneg _)) (x P h).2⟩,
    y.trans (Set.ext fun v => and_congr_right fun u => ?_)⟩
  rw [Set.forall_mem_image]
  refine forall₂_congr fun P _ => (im v u fun x => aeval (fun o : Option (Fin r) => o.elim η x) P = 0).trans (forall₂_congr fun x _ => ?_)
  rw [aeval_rename]
  exact Eq.congr_left (congrArg (aeval · P) (funext fun o => by cases o <;> rfl))

end fast_growing_bounds_algebraic.pair_factorization_definitions.triple_lift
