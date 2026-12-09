import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Independence.InfinitePi

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

/-- Independent inputs to the synchronous discrete-time noisy voter model. -/
inductive NoisyVoterRepeatCoord (V : Type*)
  | initial : V → NoisyVoterRepeatCoord V
  | fresh : ℕ → V → NoisyVoterRepeatCoord V
  | refresh : ℕ → V → NoisyVoterRepeatCoord V
  | choice : ℕ → V → NoisyVoterRepeatCoord V
  deriving DecidableEq

variable {V Ω : Type} (G : SimpleGraph V) [G.LocallyFinite]

abbrev noisyVoterRepeatValue : NoisyVoterRepeatCoord V → Type
  | .initial _ => Bool
  | .fresh _ _ => Bool
  | .refresh _ _ => Bool
  | .choice _ v => ↥(G.neighborSet v)

private instance noisyVoterRepeatNeighborMeasurable (v : V) :
    MeasurableSpace ↥(G.neighborSet v) := ⊤

private instance noisyVoterRepeatValueMeasurable :
    (i : NoisyVoterRepeatCoord V) → MeasurableSpace (noisyVoterRepeatValue G i)
  | .initial _ => Bool.instMeasurableSpace
  | .fresh _ _ => Bool.instMeasurableSpace
  | .refresh _ _ => Bool.instMeasurableSpace
  | .choice _ v => noisyVoterRepeatNeighborMeasurable G v

noncomputable def noisyVoterRepeatCoordinateLaw
    (ε : unitInterval) (hNbr : ∀ v, ∃ w, G.Adj v w) :
    (i : NoisyVoterRepeatCoord V) → Measure (noisyVoterRepeatValue G i)
  | .initial _ => bernoulliMeasure true false (⟨1/2, by norm_num, by norm_num⟩ : unitInterval)
  | .fresh _ _ => bernoulliMeasure true false (⟨1/2, by norm_num, by norm_num⟩ : unitInterval)
  | .refresh _ _ => bernoulliMeasure true false ε
  | .choice _ v => by
      letI : Nonempty (G.neighborSet v) := ⟨⟨(hNbr v).choose, (hNbr v).choose_spec⟩⟩
      let α := G.neighborSet v
      let p : PMF α := PMF.ofFintype (fun _ => (Fintype.card α : ℝ≥0∞)⁻¹) (by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _))
      exact p.toMeasure

structure NoisyVoterRepeatModel [MeasurableSpace Ω] (P : Measure Ω) where
  probability : IsProbabilityMeasure P
  connected : G.Connected
  hasNeighbor : ∀ v, ∃ w, G.Adj v w
  ε : unitInterval
  positiveNoise : 0 < (ε : ℝ)
  belowOne : (ε : ℝ) < 1
  coordinate : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i
  measurable_coordinate : ∀ i, Measurable (coordinate i)
  independent : iIndepFun coordinate P
  laws : ∀ i, HasLaw (coordinate i) (noisyVoterRepeatCoordinateLaw G ε hasNeighbor i) P

variable {G}

/-- The opinion at a vertex, with copying from the preceding time step. -/
def noisyVoterRepeatOpinion (x : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i) :
    ℕ → V → Ω → Bool
  | 0, v, ω => x (.initial v) ω
  | t+1, v, ω => if x (.refresh (t+1) v) ω then x (.fresh (t+1) v) ω
      else noisyVoterRepeatOpinion x t ((x (.choice (t+1) v) ω).val) ω

/-- The unnormalized repetition count over the start times 1 through t. -/
noncomputable def noisyVoterRepeatCount
    (x : (i : NoisyVoterRepeatCoord V) → Ω → noisyVoterRepeatValue G i)
    (u : V) (d t : ℕ) : Ω → ℝ :=
  fun ω => ∑ i ∈ Finset.Icc 1 t,
    (if noisyVoterRepeatOpinion x i u ω = noisyVoterRepeatOpinion x (i+d) u ω then 1 else 0 : ℝ)

/-- The affirmative proposition in the question asked after equation (7). -/
def wishpool_target_prop : Prop :=
  ∃ (V : Type) (G : SimpleGraph V) (localFinite : G.LocallyFinite)
    (Ω : Type) (measurable : MeasurableSpace Ω),
    letI : G.LocallyFinite := localFinite
    letI : MeasurableSpace Ω := measurable
    ∃ (P : Measure Ω) (M : NoisyVoterRepeatModel G P) (u : V) (d : ℕ),
      1 ≤ d ∧ (fun t : ℕ => variance (noisyVoterRepeatCount M.coordinate u d t) P) =o[atTop]
        (fun t => (t : ℝ))
