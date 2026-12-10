-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.StatisticalMechanics.NoisyVoter.RepetitionVarianceLinear

open MeasureTheory ProbabilityTheory Filter
open D5.S3.StatisticalMechanics.NoisyVoter.RepetitionVarianceLinear (Coord Value Model nvm W claim result)

private def noisyVoterRepeatIndex {V : Type} : Coord V → NoisyVoterRepeatCoord V
  | .initial v => .initial v
  | .fresh t v => .fresh t v
  | .refresh t v => .refresh t v
  | .choice t v => .choice t v

private theorem noisyVoterRepeatIndex_injective {V : Type} :
    Function.Injective (noisyVoterRepeatIndex (V := V)) := by
  intro i j h
  cases i <;> cases j <;> simp_all [noisyVoterRepeatIndex]

private def noisyVoterRepeatReindex {V Ω : Type} {G : SimpleGraph V}
    (x : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i) :
    (i : Coord V) → Ω → Value G i
  | .initial v => x (.initial v)
  | .fresh t v => x (.fresh t v)
  | .refresh t v => x (.refresh t v)
  | .choice t v => x (.choice t v)

private theorem noisyVoterRepeatIndependentReindex
    {ι κ Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ι → MeasurableSpace Ω} {m' : κ → MeasurableSpace Ω} {e : κ → ι}
    (he : Function.Injective e) (h : iIndep m P)
    (hm : ∀ k, m' k = m (e k)) : iIndep m' P := by
  have hm' : m' = m ∘ e := funext hm
  rw [hm']
  first
  | exact h.precomp he
  | exact iIndep.precomp he h
  | exact iIndep.precomp h he
  | exact?

private theorem noisyVoterRepeatOpinion_eq {V Ω : Type} {G : SimpleGraph V}
    (x : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i) :
    ∀ (t : ℕ) (v : V) (ω : Ω),
      nvm (noisyVoterRepeatReindex x) t v ω = noisyVoterRepeatOpinion x t v ω := by
  intro t
  induction t with
  | zero =>
      intro v ω
      rfl
  | succ t ih =>
      intro v ω
      simp only [nvm, noisyVoterRepeatOpinion, noisyVoterRepeatReindex, ih]

private theorem noisyVoterRepeatCount_eq {V Ω : Type} {G : SimpleGraph V}
    (x : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i)
    (u : V) (d t : ℕ) :
    W (noisyVoterRepeatReindex x) u d t = noisyVoterRepeatCount x u d t := by
  funext ω
  simp only [W, noisyVoterRepeatCount, noisyVoterRepeatOpinion_eq]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rintro ⟨V, G, hLoc, Ω, mΩ, P, M, u, d, hd, hLittleO⟩
  letI : G.LocallyFinite := hLoc
  letI : MeasurableSpace Ω := mΩ
  classical
  let M' : Model G P :=
    { probability := M.probability
      connected := M.connected
      hasNeighbor := M.hasNeighbor
      ε := M.ε
      positiveNoise := M.positiveNoise
      belowOne := M.belowOne
      coordinate := noisyVoterRepeatReindex M.coordinate
      measurable_coordinate := by
        intro i
        cases i with
        | initial v => exact M.measurable_coordinate (.initial v)
        | fresh t v => exact M.measurable_coordinate (.fresh t v)
        | refresh t v => exact M.measurable_coordinate (.refresh t v)
        | choice t v => exact M.measurable_coordinate (.choice t v)
      independent := by
        have h := M.independent
        unfold iIndepFun at h ⊢
        apply noisyVoterRepeatIndependentReindex noisyVoterRepeatIndex_injective h
        intro i
        cases i <;> rfl
      laws := by
        intro i
        cases i with
        | initial v => exact M.laws (.initial v)
        | fresh t v => exact M.laws (.fresh t v)
        | refresh t v => exact M.laws (.refresh t v)
        | choice t v => exact M.laws (.choice t v) }
  have hCount (t : ℕ) :
      W M'.coordinate u d t = noisyVoterRepeatCount M.coordinate u d t :=
    noisyVoterRepeatCount_eq M.coordinate u d t
  have hNot := (show claim from result) V G Ω P M' u d hd
  apply hNot
  simpa only [hCount] using hLittleO
