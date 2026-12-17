import Proofs.lattice_quotient_structure
import Proofs.relation_ring_hom_extension
import Proofs.lattice_analytic_topology
import Proofs.scheme_section_evaluation_2
import Proofs.geometric_fiber_pullback

namespace vanishing_ideal_cone_geometry

open CategoryTheory AlgebraicGeometry Limits MvPolynomial galois_stabilizer_arithmetic kz_exponential_property
variable {K F : intermediate_field_Q_galois_stabilizer_arithmetic} {A : proper_integral_group_object_galois_stabilizer_arithmetic K} {B : proper_integral_group_object_galois_stabilizer_arithmetic F} {ι κ : Type} [Finite ι] [Finite κ]
namespace scheme_section_evaluation

theorem loc_scale {R S J σ : Type} [CommRing R] [CommRing S] (e : S →+* R) {π : σ → J}
    {p : MvPolynomial σ S} {d : J →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s => Finsupp.single (π s) 1) p d) (a : J → R) (z : σ → R) :
    eval₂ e (fun s => a (π s) * z s) p = (d.prod fun j n => a j ^ n) * eval₂ e z p := by
  have k : ∀ m : σ →₀ ℕ, ((Finsupp.weight (fun s => Finsupp.single (π s) 1) m).prod
      fun j n => a j ^ n) = m.prod fun s n => a (π s) ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [map_add, Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _), hf, hg,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _]
    | single s n => simp [Finsupp.weight_single]
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [← hp (mem_support_iff.1 hm), k, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

variable {R : Type} [CommRing R] {T Y : Scheme.{0}} {V : T.Opens} {P : Spec (.of R) ⟶ T}

noncomputable def scheme_section_ring_hom (h : ⊤ ≤ P ⁻¹ᵁ V) : Γ(T, V) →+* R :=
  (P.appLE V ⊤ h ≫ (Scheme.ΓSpecIso (.of R)).hom).hom

theorem ev_eq_section_hom (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) : ev P V s = scheme_section_ring_hom h s := dif_pos h

theorem pull_evaluation_commutes (h : ⊤ ≤ P ⁻¹ᵁ V) (f : T ⟶ Y) {U : Y.Opens} (k : V ≤ f ⁻¹ᵁ U) (s : Γ(Y, U)) :
    ev P V (f.appLE U V k s) = ev (P ≫ f) U s := by
  rw [ev, ev, dif_pos h, dif_pos (show ⊤ ≤ (P ≫ f) ⁻¹ᵁ U from fun x hx => k (h hx)),
    ← Scheme.Hom.appLE_comp_appLE P f U V ⊤ k h]
  rfl

theorem ev_spec_iso_inv_eq_ring_hom {S : Type} [CommRing S] (e : S →+* R) (a : S) :
    ev (spec_map_of_ring_hom_galois_stabilizer_spec e) ⊤ ((Scheme.ΓSpecIso (.of S)).inv a) = e a := by
  rw [ev, dif_pos (show ⊤ ≤ spec_map_of_ring_hom_galois_stabilizer_spec e ⁻¹ᵁ ⊤ from le_top)]
  refine Eq.trans ?_ (congrArg e (Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of S)) a))
  exact congrArg (fun f => f.hom ((Scheme.ΓSpecIso (.of S)).inv a))
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom e))

theorem ev_nonzero_iff_basic_open_containment {Ω : Type} [Field Ω] {P : Spec (.of Ω) ⟶ T} (h : ⊤ ≤ P ⁻¹ᵁ V) (s : Γ(T, V)) :
    ⊤ ≤ P ⁻¹ᵁ T.basicOpen s ↔ ev P V s ≠ 0 := by
  have := Scheme.basicOpen_appLE P ⊤ V h s
  rw [top_inf_eq] at this
  rw [← this, basicOpen_eq_of_affine', ev, dif_pos h]
  generalize (Scheme.ΓSpecIso (.of Ω)).hom (P.appLE V ⊤ h s) = a
  refine ⟨fun k e => ?_, fun k x _ e => x.2.ne_top (Ideal.eq_top_of_isUnit_mem _ e k.isUnit)⟩
  exact k (Set.mem_univ (IsLocalRing.closedPoint Ω)) (e ▸ Ideal.zero_mem _)

theorem existence_of_global_section_interpolating {L : Type} [Field L] {X : Over (Spec (.of L))} (c : affine_cover_data_vanishing_ideal_cone_geometry X ι)
    (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) {J : Type} (f : J → (T ⟶ X.left)) (j : J → ι)
    (hV : ∀ a, V ≤ f a ⁻¹ᵁ c.U (j a)) (p : MvPolynomial (Σ _ : J, ι) algebraic_closure_Q_galois_stabilizer_arithmetic) :
    ∃ s : Γ(T, V), ∀ (R : Type) [CommRing R] (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R) (P : Spec (.of R) ⟶ T),
      P ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e → ⊤ ≤ P ⁻¹ᵁ V → ev P V s =
        eval₂ e (fun s => ev (P ≫ f s.1) (c.U (j s.1)) (c.t (j s.1) s.2)) p := by
  let k : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Γ(T, V) := ((Scheme.ΓSpecIso (.of algebraic_closure_Q_galois_stabilizer_arithmetic)).inv ≫ t.appLE ⊤ V le_top).hom
  let z : (Σ _ : J, ι) → Γ(T, V) := fun s =>
    (f s.1).appLE (c.U (j s.1)) V (hV s.1) (c.t (j s.1) s.2)
  refine ⟨eval₂ k z p, fun R _ e P hP h => ?_⟩
  rw [ev_eq_section_hom h, eval₂_comp_left]
  congr 1
  · refine RingHom.ext fun a => (ev_eq_section_hom h _).symm.trans ((pull_evaluation_commutes h t le_top _).trans ?_)
    rw [hP]
    exact ev_spec_iso_inv_eq_ring_hom e a
  · exact funext fun s => (ev_eq_section_hom h _).symm.trans (pull_evaluation_commutes h _ _ _)

theorem locally_of_finite_type_iff_dense_points (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) [LocallyOfFiniteType t] :
    dense_in_closed_open {P : Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ T | P ≫ t = 𝟙 _} := fun C V hC hV h => by
  have : LocallyOfFiniteType (Over.mk t).hom := ‹_›
  obtain ⟨_, ⟨P, rfl⟩, k⟩ := alg_closed_surjectivity_vanishing_ideal_cone_geometry (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) (Over.mk t) C V hC hV h
  exact ⟨P.left, (Over.w P).trans (local_term_lattice_bound.spec_map_id algebraic_closure_Q_galois_stabilizer_arithmetic), k⟩

theorem maps_to_zero (t : T ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic)) [LocallyOfFiniteType t] [IsReduced T] {s : Γ(T, V)}
    (h : ∀ P : Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) ⟶ T, P ≫ t = 𝟙 _ → ⊤ ≤ P ⁻¹ᵁ V → ev P V s = 0) : s = 0 := by
  refine eq_zero_of_basicOpen_eq_bot s (by_contra fun n => ?_)
  obtain ⟨P, h1, h2⟩ := locally_of_finite_type_iff_dense_points t Set.univ (T.basicOpen s) isClosed_univ (T.basicOpen s).2 (by
    rw [Set.univ_inter]
    exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).1 n)
  have k : ⊤ ≤ P ⁻¹ᵁ T.basicOpen s := fun x _ => (h2 ⟨x, rfl⟩).2
  have k' : ⊤ ≤ P ⁻¹ᵁ V := fun x hx => T.basicOpen_le s (k hx)
  exact (ev_nonzero_iff_basic_open_containment k' s).1 k (h P h1 k')

end scheme_section_evaluation

open scheme_section_evaluation local_term_lattice_bound

open scoped CategoryTheory.MonObj in
theorem scheme_section_evaluation.additive_polynomial_identity_finite_index {I : Type} [Finite I] (c : affine_cover_data_vanishing_ideal_cone_geometry A.X I) {x : main_structure_unitary_approximation_setup A → I → algebraic_closure_Q_galois_stabilizer_arithmetic} (hx : ∀ P, c.solution_point_data P.additive_spec_hom_left_component (x P))
    {p : MvPolynomial (Σ _ : Fin 3, I) algebraic_closure_Q_galois_stabilizer_arithmetic} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, I => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R) (P Q : tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) {y : Fin 3 → I → R}
    (hy : ∀ j, c.solution_point_data (![P, Q, P + Q] j).additive_spec_hom_left_component (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 := by
  let u : map_stab A ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.snd _ _
  let t : pullback u u ⟶ Spec (.of algebraic_closure_Q_galois_stabilizer_arithmetic) := pullback.fst u u ≫ u
  have : IsLocallyNoetherian (map_stab A) := LocallyOfFiniteType.isLocallyNoetherian u
  have : IsIntegral (pullback u u) := inferInstance
  let a : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.fst u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition]; exact (Category.assoc _ _ _).symm))
  let b : Over.mk (t ≫ spec_map_of_ring_hom_galois_stabilizer_spec (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic)) ⟶ A.X :=
    Over.homMk (pullback.snd u u ≫ pullback.fst _ _) ((Category.assoc _ _ _).trans (by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ _) pullback.condition.symm))
  let f : Fin 3 → (pullback u u ⟶ A.X.left) := ![a.left, b.left, (a * b).left]
  have hf : ∀ {Ω : Type} [CommRing Ω] {e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* Ω} {i : K →+* Ω}
      (ha : e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic) = i) (s : Spec (.of Ω) ⟶ pullback u u)
      (hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e) {P Q : tree_truncation_data A i}, lift_to_over_mk t ha s hs ≫ a = P.hom →
      lift_to_over_mk t ha s hs ≫ b = Q.hom → ∀ j, s ≫ f j = (![P, Q, P + Q] j).additive_spec_hom_left_component := by
    intro Ω _ e i ha s hs P Q h1 h2 j
    fin_cases j
    · exact congrArg CommaMorphism.left h1
    · exact congrArg CommaMorphism.left h2
    · have := MonObj.comp_mul (lift_to_over_mk t ha s hs) a b
      rw [h1, h2] at this
      exact congrArg CommaMorphism.left this
  choose j aeval_ring_hom_transcendence_composite_result j_cusp_form_discriminant_decay h_main_implication using hy
  obtain ⟨z, hz⟩ := existence_of_global_section_interpolating (V := ⨅ i, f i ⁻¹ᵁ c.U (j i)) c t f j (fun i => iInf_le _ i) p
  have z0 : z = 0 := maps_to_zero t fun s hs hV => by
    have hs' : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) := hs.trans (spec_map_id algebraic_closure_Q_galois_stabilizer_arithmetic).symm
    have k := hf (id_comp_algebraMap_eq_algebraMap K) s hs' (P := morphism_to_additive_family_element _) (Q := morphism_to_additive_family_element _) rfl rfl
    generalize morphism_to_additive_family_element (lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap K) s hs' ≫ a) = P' at k
    generalize morphism_to_additive_family_element (lift_to_over_mk t (id_comp_algebraMap_eq_algebraMap K) s hs' ≫ b) = Q' at k
    have m := fun i => affine_cover_data_vanishing_ideal_cone_geometry.solution_point_data.adjoin_subalgebra c (hx (![P', Q', P' + Q'] i)) (j i)
    have n : ∀ i, IsUnit (x (![P', Q', P' + Q'] i) (j i)) := fun i => (m i).1.1 (by
      rw [← k]
      exact fun w hw => iInf_le (fun i => f i ⁻¹ᵁ c.U (j i)) i (hV hw))
    have := loc_scale (RingHom.id algebraic_closure_Q_galois_stabilizer_arithmetic) hp (fun i => x (![P', Q', P' + Q'] i) (j i))
      fun s' => ev (s ≫ f s'.1) (c.U (j s'.1)) (c.t (j s'.1) s'.2)
    simp only [k, ← fun i => (m i).2 (n i)] at this
    rw [hz _ _ s hs' hV]
    simp only [k]
    exact (mul_eq_zero.1 (this.symm.trans (h P' Q'))).resolve_left
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (n i).ne_zero)
  let s : Spec (.of R) ⟶ pullback u u := pullback.lift (point_to_pullback_map e rfl P) (point_to_pullback_map e rfl Q)
    ((lift_to_spec_pullback_snd _ _ _).trans (lift_to_spec_pullback_snd _ _ _).symm)
  have hs : s ≫ t = spec_map_of_ring_hom_galois_stabilizer_spec e := (pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_snd _ _ _)
  have k := hf rfl s hs (P := P) (Q := Q)
    (Over.OverMorphism.ext ((pullback.lift_fst_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _)))
    (Over.OverMorphism.ext ((pullback.lift_snd_assoc _ _ _ _).trans (lift_to_spec_pullback_fst _ _ _)))
  have hV : ⊤ ≤ s ⁻¹ᵁ ⨅ i, f i ⁻¹ᵁ c.U (j i) := fun w hw => by
    have : ∀ i, s w ∈ f i ⁻¹ᵁ c.U (j i) := fun i => (k i ▸ aeval_ring_hom_transcendence_composite_result i) hw
    change s w ∈ ((⨅ i, f i ⁻¹ᵁ c.U (j i) : (pullback u u).Opens) : Set _)
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.mem_iInter.2 this
  have v := hz R e s hs hV
  rw [z0, ev_eq_section_hom hV, map_zero] at v
  simp only [k] at v
  rw [show (fun s : Σ _ : Fin 3, I => y s.1 s.2) = _ from funext fun s => h_main_implication s.1 s.2,
    loc_scale e hp fun i => y i (j i), ← v, mul_zero]

theorem additive_polynomial_identity_general_index (c : affine_cover_data_vanishing_ideal_cone_geometry A.X ι) {x : main_structure_unitary_approximation_setup A → ι → algebraic_closure_Q_galois_stabilizer_arithmetic} (hx : ∀ P, c.solution_point_data P.additive_spec_hom_left_component (x P))
    {p : MvPolynomial (Σ _ : Fin 3, ι) algebraic_closure_Q_galois_stabilizer_arithmetic} {d : Fin 3 →₀ ℕ}
    (hp : IsWeightedHomogeneous (fun s : Σ _ : Fin 3, ι => Finsupp.single s.1 1) p d)
    (h : ∀ P Q, eval (fun s => x (![P, Q, P + Q] s.1) s.2) p = 0) (R : Type) [CommRing R]
    (e : algebraic_closure_Q_galois_stabilizer_arithmetic →+* R) (P Q : tree_truncation_data A (e.comp (algebraMap K algebraic_closure_Q_galois_stabilizer_arithmetic))) {y : Fin 3 → ι → R}
    (hy : ∀ j, c.solution_point_data (![P, Q, P + Q] j).additive_spec_hom_left_component (y j)) : eval₂ e (fun s => y s.1 s.2) p = 0 :=
  additive_polynomial_identity_finite_index c hx hp h R e P Q hy

end vanishing_ideal_cone_geometry
