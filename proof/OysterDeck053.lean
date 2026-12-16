import OysterForks
namespace K3.Oyster
set_option maxHeartbeats 220000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 1500000
theorem OysterDeck053OKc7632 : Span terminate 7632 7656:=spanProof terminate 7632 24 (by decide +kernel)
theorem OysterDeck053OKc7656 : Span terminate 7656 7680:=spanProof terminate 7656 24 (by decide +kernel)
theorem OysterDeck053OKc7680 : Span terminate 7680 7704:=spanProof terminate 7680 24 (by decide +kernel)
theorem OysterDeck053OKc7704 : Span terminate 7704 7728:=spanProof terminate 7704 24 (by decide +kernel)
theorem OysterDeck053OKc7728 : Span terminate 7728 7752:=spanProof terminate 7728 24 (by decide +kernel)
theorem OysterDeck053OKc7752 : Span terminate 7752 7776:=spanProof terminate 7752 24 (by decide +kernel)
theorem OysterDeck053OK : Span terminate 7632 7776:=(spanJoin (spanJoin OysterDeck053OKc7632 (spanJoin OysterDeck053OKc7656 OysterDeck053OKc7680)) (spanJoin OysterDeck053OKc7704 (spanJoin OysterDeck053OKc7728 OysterDeck053OKc7752)))
end K3.Oyster
